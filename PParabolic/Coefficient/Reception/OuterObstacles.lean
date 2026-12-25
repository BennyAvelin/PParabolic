/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Penalty.Definitions
import PParabolic.Coefficient.Foundations.Representatives
import PParabolic.Coefficient.Penalty.Basic
import PParabolic.Coefficient.Penalty.RieszBounds
import PParabolic.Coefficient.Obstacle.BoundedLimit
import PParabolic.Equation.Weak.Testing.TestDerivatives
import PParabolic.Analysis.TestFunctions.SmoothTestWeakConvergence

/-! Outer obstacle constructions and convergence for the compact potential. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped ContDiff Topology

namespace PParabolic.Coefficient.Internal

/-- Construct the ordered outer family inside a prescribed open part of the cylinder. -/
private theorem outer_obstacles_in {n : ℕ} (d : CapacityDatum n)
    (O : Set (Space n × ℝ)) (hO : IsOpen O) (hKO : d.compactSet ⊆ O)
    (hOQ : O ⊆ cylinder d.toReferenceCylinder) :
    ∃ (ψ : ℕ → ObstacleDatum d.domain d.bottom) (N : ℕ → Set (Space n × ℝ)),
      IsOuterObstacleFamily d ψ N ∧ (∀ l, N l ⊆ O) ∧
      (∀ l, ContDiff ℝ (⊤ : ℕ∞) (ψ l).function ∧
        d.compactSet ⊆ interior {z | (ψ l).function z = d.height}) ∧
      ∀ U : Set (Space n × ℝ), IsOpen U → d.compactSet ⊆ U →
        ∀ᶠ l in atTop, N l ⊆ U := by
  obtain ⟨χ, S, _, hSO, hχ, hχanti, hneighborhood⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs
      O hO d.compactSet d.isCompact hKO
  let N (l : ℕ) := tsupport (χ l)
  have hNO (l : ℕ) : N l ⊆ O := (hχ l).2.2.1.trans hSO
  have hNQ (l : ℕ) : N l ⊆ cylinder d.toReferenceCylinder := (hNO l).trans hOQ
  have hNanti : Antitone N := by
    intro i j hij
    apply closure_mono
    intro z hz hzi
    have hj : χ j z ≤ χ i z := hχanti z hij
    change χ i z = 0 at hzi
    rw [hzi] at hj
    exact hz (le_antisymm hj ((hχ j).2.2.2.2 z).1)
  have hKN (l : ℕ) : d.compactSet ⊆ interior (N l) := by
    refine (hχ l).2.2.2.1.trans (interior_mono ?_)
    intro z hz
    apply subset_tsupport
    change χ l z = 1 at hz
    simpa only [Function.mem_support, hz] using (one_ne_zero : (1 : ℝ) ≠ 0)
  have hNinter : (⋂ l, N l) = d.compactSet := by
    apply Subset.antisymm
    · intro z hz
      by_contra hzk
      have hKsub : d.compactSet ⊆ ({z} : Set (Space n × ℝ))ᶜ := by
        intro y hy
        simpa using fun h : y = z => hzk (h ▸ hy)
      obtain ⟨l, hl⟩ := eventually_atTop.mp
        (hneighborhood _ isClosed_singleton.isOpen_compl hKsub)
      exact (hl l le_rfl (mem_iInter.mp hz l)) (mem_singleton z)
    · exact subset_iInter fun l => (hKN l).trans interior_subset
  have hψsupport (l : ℕ) : tsupport (fun z => d.height * χ l z) ⊆ N l :=
    tsupport_mul_subset_right
  let ψ (l : ℕ) : ObstacleDatum d.domain d.bottom :=
    { function := fun z => d.height * χ l z
      nonneg := fun z => mul_nonneg d.height_pos.le ((hχ l).2.2.2.2 z).1
      bounded := ⟨d.height, by
        rintro _ ⟨z, rfl⟩
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left ((hχ l).2.2.2.2 z).2 d.height_pos.le⟩
      compactSupport := (hχ l).2.1.mul_left
      support_subset := (hψsupport l).trans ((hNQ l).trans
        (cylinder_subset_continuation d.toReferenceCylinder)) }
  have hψone (l : ℕ) :
      d.compactSet ⊆ interior {z | (ψ l).function z = d.height} := by
    refine (hχ l).2.2.2.1.trans (interior_mono ?_)
    intro z hz
    change χ l z = 1 at hz
    change d.height * χ l z = d.height
    rw [hz, mul_one]
  refine ⟨ψ, N, ⟨hNanti, hNinter, ?_, ?_⟩, hNO, ?_, hneighborhood⟩
  · intro l
    refine ⟨(hχ l).2.1, hKN l, hNQ l, hψsupport l, fun z => ⟨?_, ?_⟩⟩
    · change d.height * χ l z ≤ d.height
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left ((hχ l).2.2.2.2 z).2 d.height_pos.le
    · intro hz
      exact (show z ∈ {y | (ψ l).function y = d.height} from interior_subset (hψone l hz))
  · intro z i j hij
    exact mul_le_mul_of_nonneg_left (hχanti z hij) d.height_pos.le
  · exact fun l => ⟨contDiff_const.mul (hχ l).1, hψone l⟩

/-- Smooth outer obstacles in the fixed compact aperture for Lemma 4.7. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionOuterObstacles {n : ℕ}
    (p : Exponent) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1/4)
    (L r q : ℝ) (hL : 4 < L) (hr : 0 < r) (hq : 0 < q)
    (d : PParabolic.Coefficient.CapacityDatum n) (hd : IsReceptionDatum p L r q d) :
    ∃ (ψ : ℕ → ObstacleDatum d.domain d.bottom) (N : ℕ → Set (Space n × ℝ)),
      IsOuterObstacleFamily d ψ N ∧
      (∀ l, N l ⊆ outerSourceBox (n := n) r (receptionTime p r q) ε) ∧
      ∀ l, ContDiff ℝ (⊤ : ℕ∞) (ψ l).function := by
  let s := receptionTime p r q
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  let O := euclideanBall (n := n) ((1 + ε) * r) ×ˢ Ioo ((-4 - ε) * s) ((-2 + ε) * s)
  have hO : IsOpen O := (Analysis.isOpen_euclideanBall _).prod isOpen_Ioo
  obtain ⟨hD, hb, ht, hKsource⟩ := hd
  have hKO : d.compactSet ⊆ O := by
    have hclosure : closure (euclideanBall (n := n) r) ⊆ {x | spatialLength x ≤ r} :=
      closure_minimal (fun _ hx => (show spatialLength _ < r from hx).le)
        (isClosed_le Analysis.continuous_spatialLength continuous_const)
    intro z hz
    have hz' := hKsource hz
    change z.1 ∈ closure (euclideanBall r) ∧ z.2 ∈ Icc (-4 * s) (-2 * s) at hz'
    change spatialLength z.1 < (1 + ε) * r ∧ z.2 ∈ Ioo ((-4 - ε) * s) ((-2 + ε) * s)
    refine ⟨(hclosure hz'.1).trans_lt ?_, ?_, ?_⟩
    · simpa only [one_mul] using
        mul_lt_mul_of_pos_right (show 1 < 1 + ε by linarith) hr
    · exact (mul_lt_mul_of_pos_right (by linarith only [hε₀]) hs).trans_le hz'.2.1
    · exact hz'.2.2.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hε₀]) hs)
  have hOQ : O ⊆ cylinder d.toReferenceCylinder := by
    intro z hz
    change z.1 ∈ d.domain.carrier ∧ z.2 ∈ Ioo d.bottom d.top
    rw [hD, hb, ht]
    change spatialLength z.1 < (1 + ε) * r ∧
      ((-4 - ε) * s < z.2 ∧ z.2 < (-2 + ε) * s) at hz
    refine ⟨hz.1.trans (mul_lt_mul_of_pos_right (by linarith only [hL, hε₁]) hr),
      (mul_lt_mul_of_pos_right (by linarith only [hε₁]) hs).trans hz.2.1, ?_⟩
    exact hz.2.2.trans ((mul_lt_mul_of_pos_right (show -2 + ε < 1 by linarith only [hε₁])
      hs).trans_eq (one_mul s))
  obtain ⟨ψ, N, hfamily, hNO, hsmooth, _⟩ := outer_obstacles_in d O hO hKO hOQ
  exact ⟨ψ, N, hfamily, fun l => (hNO l).trans fun _ hz =>
    ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩, fun l => (hsmooth l).1⟩

/-- Smooth decreasing outer obstacles for the compact-potential construction
in the fixed condenser, with supports eventually in every open neighborhood. -/
theorem _root_.PParabolic.Coefficient.Internal.generalOuterObstacles {n : ℕ}
    (d : PParabolic.Coefficient.CapacityDatum n) :
    ∃ (ψ : ℕ → ObstacleDatum d.domain d.bottom) (N : ℕ → Set (Space n × ℝ)),
      IsOuterObstacleFamily d ψ N ∧
      (∀ l, ContDiff ℝ (⊤ : ℕ∞) (ψ l).function ∧
        d.compactSet ⊆ interior {z | (ψ l).function z = d.height}) ∧
      ∀ U : Set (Space n × ℝ), IsOpen U → d.compactSet ⊆ U →
        ∀ᶠ l in atTop, N l ⊆ U := by
  obtain ⟨ψ, N, hfamily, _, hsmooth, hneighborhood⟩ :=
    outer_obstacles_in d _ (isOpen_cylinder d.toReferenceCylinder) d.subset Subset.rfl
  exact ⟨ψ, N, hfamily, hsmooth, hneighborhood⟩

open MeasureTheory
open scoped ENNReal InnerProductSpace

open Analysis.Internal.Comparison (lowerRegularization_is_lsc_envelope)
open Equation.LocalEnergy.Weak (testTimeDerivative testSpatialGradient)
open Equation.Internal.LocalEnergy.Weak.Raw (HasEnergyOnOpen)

private abbrev Point (n : ℕ) := Space n × ℝ
private abbrev VectorField (n : ℕ) := Point n → HilbertVec n

/-- The compact band estimate gives a coherent limit gradient and passes
the signed Riesz pairings to the almost everywhere value limit. -/
private theorem bounded_riesz_pairing_limit_ae {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A] {U : Set (Point n)} (hU : IsOpen U)
    (B : ℝ) (u : ℕ → Point n → ℝ) (G : ℕ → VectorField n) (μ : ℕ → Measure U)
    (hu : ∀ i, IsRieszMeasureWith p A U (u i) (G i) (μ i))
    (hb : ∀ i z, z ∈ U → u i z ∈ Icc 0 B) (v : Point n → ℝ)
    (hl : ∀ᵐ z ∂volume.restrict U, Tendsto (fun i => u i z) atTop (𝓝 (v z))) :
    ∃ H, Coefficient.IsWeakSupersolutionWith p A U v H ∧
      ∀ φ : Analysis.smoothTestSubmodule U,
        Tendsto (fun i => ∫ z in U, weakIntegrand A (u i) (G i) φ z) atTop
          (𝓝 (∫ z in U, weakIntegrand A v H φ z)) := by
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hb' (i : ℕ) : ∀ᵐ z ∂volume.restrict U, 0 ≤ u i z ∧ u i z ≤ M :=
    (ae_restrict_mem hU.measurableSet).mono
      (fun z hz => ⟨(hb i z hz).1, (hb i z hz).2.trans (le_max_left B 0)⟩)
  have hbn (i : ℕ) : ∀ᵐ z ∂volume.restrict U, ‖u i z‖ ≤ M :=
    (hb' i).mono fun _ hz => (Real.norm_of_nonneg hz.1).trans_le hz.2
  have hG := Internal.rieszGradientBound (ν := ν) (Λ := Λ) A hU hM u G μ hu hbn
  have hF := Internal.rieszFluxBounds p (ν := ν) (Λ := Λ) A G hG
  have hF' (K : Set (Point n)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ i, MemLp (fun z => A z (G i z)) p.dual.q (volume.restrict K) ∧
        eLpNorm (fun z => A z (G i z)) 1 (volume.restrict K) ≤ ENNReal.ofReal D := by
    obtain ⟨C, D, hC, hD, hbound⟩ := hF K hK hKU
    exact ⟨D, hD, fun i => ⟨(hbound i).1, (hbound i).2.2⟩⟩
  have hF₁ (K : Set (Point n)) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ i, MemLp (fun z => A z (G i z)) 1 (volume.restrict K) ∧
        eLpNorm (fun z => A z (G i z)) 1 (volume.restrict K) ≤ ENNReal.ofReal D := by
    let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    obtain ⟨D, hD, hbound⟩ := hF' K hK hKU
    exact ⟨D, hD, fun i => ⟨(hbound i).1.mono_exponent p.dual.q_one_lt.le, (hbound i).2⟩⟩
  have hmass := Internal.rieszMassBound hU hM u G μ hu hbn hF₁
  have hcap := Internal.rieszDefectBand p (ν := ν) (Λ := Λ) A hU hM u G μ hu hbn hF' hmass
  have hdiff := Coefficient.Internal.gradient_cauchy_of_band (by omega : 1 ≤ n) p (ν := ν) (Λ := Λ)
    A hU u G v (fun i => (hu i).1.rawEnergy.1) hl hG hcap
  obtain ⟨H, hHm, hlocal⟩ :=
    Regularity.Internal.LocalEnergy.Weak.exists_global_limit_of_compact_cauchy p U hU G hG
      (fun K hK hKU δ hδ => by
        simpa only [prod_atTop_atTop_eq] using hdiff K hK hKU δ hδ)
  have hval := Regularity.Internal.LocalEnergy.Weak.bounded_values_tendsto_eLpNorm p U M u v
    (fun i => (hu i).1.rawEnergy.1) hb' hl
  have henergy : HasEnergyOnOpen p U v H := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun i => (hu i).1.rawEnergy.1) hl, hHm, ?_⟩
    intro D hD hDc a b hab hQ
    let K := closure D ×ˢ Icc a b
    have hK : IsCompact K := hDc.prod isCompact_Icc
    have hm : Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict K := by
      rw [show Equation.LocalEnergy.Weak.cylinderMeasure D a b =
        volume.restrict (spaceTimeCylinder D a b) from Measure.prod_restrict D (Ioo a b)]
      apply Measure.restrict_mono _ le_rfl
      intro z hz
      exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    obtain ⟨hHmem, hHlim, _⟩ := hlocal K hK hQ
    obtain ⟨hvmem, hvlim⟩ := hval K hK hQ
    exact Equation.LocalEnergy.Weak.HasEnergyOn.Internal.of_valueLp_gradientL1_limit p D
      (hDc.isBounded.subset subset_closure) a b u G v H
      (fun i => (hu i).1.rawEnergy.2.2 D hD hDc a b hab hQ)
      (hvmem.mono_measure hm) (hHmem.mono_measure hm)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvlim
        (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hm))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHlim
        (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ hm))
  have htest (φ : Analysis.smoothTestSubmodule U) :
      Tendsto (fun i => ∫ z in U, weakIntegrand A (u i) (G i) φ z) atTop
        (𝓝 (∫ z in U, weakIntegrand A v H φ z)) := by
    let K := tsupport φ.val
    let m := (volume : Measure (Point n)).restrict K
    have hK : IsCompact K := φ.property.2.1
    have hKU : K ⊆ U := φ.property.2.2
    let : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    let F (i : ℕ) : VectorField n := fun z => A z (G i z)
    let L : VectorField n := fun z => A z (H z)
    obtain ⟨C, _, hC, _, hFm⟩ := hF K hK hKU
    have hfm : TendstoInMeasure m F atTop L := by
      apply (exists_seq_tendstoInMeasure_atTop_iff fun i => (hFm i).1.aestronglyMeasurable).mpr
      intro σ hσ
      obtain ⟨τ, hτ, hlimG⟩ := ((hlocal K hK hKU).2.2.comp hσ.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨τ, hτ, ?_⟩
      filter_upwards [hlimG, ae_mono (Measure.restrict_le_self (s := K))
        (IsPStructure.continuous (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz hc
      exact (hc.tendsto (H z)).comp hz
    obtain ⟨hL, hF1⟩ := Internal.tendsto_eLpNorm_one_of_bounded_eLpNorm m p.dual F L
      (fun i => (hFm i).1) C hC (fun i => (hFm i).2.1) hfm
    obtain ⟨hv, hvlim⟩ := hval K hK hKU
    have hui (i : ℕ) := ((hu i).1.rawEnergy.memLp_compact hU hK hKU).1
    let dt := testTimeDerivative φ.val
    let dx := testSpatialGradient φ.val
    have hdt : MemLp dt p.dual.q m :=
      Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q m
    have hdx : MemLp dx ∞ m :=
      Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 ∞ m
    let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    have ht := Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_integral_mul_fixed hdt hv hui hvlim
    obtain ⟨hFi, hLi, hs⟩ :=
      Regularity.Internal.LocalEnergy.Weak.tendsto_integral_inner_of_eLpNorm_one_sub m F L dx
        (fun i => (hFm i).1.integrable p.dual.q_one_lt.le) (hL.integrable p.dual.q_one_lt.le) hdx hF1
    have hsplit (w : Point n → ℝ) (J : VectorField n) (hw : MemLp w p.q m)
        (hJ : Integrable (fun z => inner ℝ (A z (J z)) (dx z)) m) :
        (∫ z in U, weakIntegrand A w J φ z) =
          -(∫ z, dt z * w z ∂m) + ∫ z, inner ℝ (A z (J z)) (dx z) ∂m := by
      have hoff (z : Point n) (hz : z ∉ K) : weakIntegrand A w J φ z = 0 :=
        weakIntegrand_eq_zero_of_notMem_tsupport hz
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => hoff z (fun hk => hz (hKU hk))),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
      have heq : weakIntegrand A w J φ = fun z =>
          -(dt z * w z) + inner ℝ (A z (J z)) (dx z) := by
        funext z
        simp only [weakIntegrand, dt, dx, neg_mul, mul_comm (w z)]
      rw [heq]
      have htInt : Integrable (fun z => -(dt z * w z)) m := (hdt.integrable_mul hw).neg
      calc
        _ = (∫ z, -(dt z * w z) ∂m) + ∫ z, inner ℝ (A z (J z)) (dx z) ∂m :=
          integral_add htInt hJ
        _ = _ := by rw [integral_neg]
    simp_rw [hsplit (u _) (G _) (hui _) (hFi _), hsplit v H hv hLi]
    exact ht.neg.add hs
  refine ⟨H, ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hU henergy MemLp.zero, fun φ hφ => ?_⟩, htest⟩
  simpa only [Pi.zero_apply, zero_mul, integral_zero] using ge_of_tendsto (htest φ)
    (Eventually.of_forall fun i => by
      rw [(hu i).2.2.2 φ]
      exact integral_nonneg (fun z : U => hφ z.val))

/-- Bounded Riesz pairings converge along an almost everywhere value limit. -/
theorem _root_.PParabolic.Coefficient.Internal.boundedRieszPairingLimitAE
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A] {U : Set (Space n × ℝ)} (hU : IsOpen U)
    (B : ℝ) (u : ℕ → Space n × ℝ → ℝ) (G : ℕ → Space n × ℝ → HilbertVec n) (μ : ℕ → Measure U)
    (hu : ∀ i, IsRieszMeasureWith p A U (u i) (G i) (μ i))
    (hb : ∀ i z, z ∈ U → u i z ∈ Icc 0 B) (v : Space n × ℝ → ℝ)
    (hl : ∀ᵐ z ∂volume.restrict U, Tendsto (fun i => u i z) atTop (𝓝 (v z))) :
    ∃ H, Coefficient.IsWeakSupersolutionWith p A U v H ∧
      ∀ φ : Analysis.smoothTestSubmodule U,
        Tendsto (fun i => ∫ z in U, weakIntegrand A (u i) (G i) φ z) atTop
          (𝓝 (∫ z in U, weakIntegrand A v H φ z)) :=
  bounded_riesz_pairing_limit_ae hn p (ν := ν) (Λ := Λ) A hU B u G μ hu hb v hl

private theorem eventually_subset_of_outer_family {n : ℕ} {d : CapacityDatum n}
    {ψ : ℕ → ObstacleDatum d.domain d.bottom} {N : ℕ → Set (Space n × ℝ)}
    (hψ : IsOuterObstacleFamily d ψ N) {V : Set (Space n × ℝ)} (hV : IsOpen V)
    (hKV : d.compactSet ⊆ V) :
    ∀ᶠ l in atTop, N l ⊆ V := by
  by_contra h
  have hnonempty (l : ℕ) : (N l \ V).Nonempty := by
    by_contra hl
    have hl' : N l ⊆ V := fun z hz => by
      by_contra hzV
      exact hl ⟨z, hz, hzV⟩
    exact h (eventually_atTop.mpr ⟨l, fun j hj => (hψ.1 hj).trans hl'⟩)
  have hc : IsCompact (N 0 \ V) := ((hψ.2.2.1 0).1).diff hV
  have hinter : (⋂ l : ℕ, N l \ V).Nonempty := by
    apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · exact fun i => sdiff_subset_sdiff_left (hψ.1 (Nat.le_succ i))
    · exact hnonempty
    · exact hc
    · exact fun l => ((hψ.2.2.1 l).1.isClosed).sdiff hV
  obtain ⟨z, hz⟩ := hinter
  have hzK : z ∈ d.compactSet := hψ.2.1 ▸ mem_iInter.mpr (fun l => (mem_iInter.mp hz l).1)
  exact (mem_iInter.mp hz 0).2 (hKV hzK)

/-- The decreasing limit is squeezed between the compact raw reduction and its
lower regularization. A.e. equality of those two endpoints identifies the limit. -/
private theorem outer_reduction_squeeze {n : ℕ} {p : Exponent} {A : StructureOperator n}
    (d : CapacityDatum n) (ψ : ℕ → ObstacleDatum d.domain d.bottom)
    (N : ℕ → Set (Space n × ℝ)) (hψ : IsOuterObstacleFamily d ψ N)
    (v : ℕ → Space n × ℝ → ℝ) (hv : ∀ l, IsObstaclePotential p A d.toReferenceCylinder (ψ l) (v l))
    (hc : _root_.PParabolic.Coefficient.IsSuperparabolic p A (continuation d.domain d.bottom) (fun _ => (d.height : EReal))) :
    ∀ z : continuation d.domain d.bottom,
      Tendsto (fun l => v l z.val) atTop (𝓝 (sInf (range (fun l => v l z.val)))) ∧
      Internal.continuationReduction p A d z ≤ ((sInf (range (fun l => v l z.val)) : ℝ) : EReal) ∧
      ((sInf (range (fun l => v l z.val)) : ℝ) : EReal) ≤
        _root_.PParabolic.Coefficient.pointwiseReduction p A d.domain d.bottom (compactObstacle d) z := by
  let U := continuation d.domain d.bottom
  have hU := isOpen_continuation d.domain d.bottom
  intro z
  let b := sInf (range fun l => v l z.val)
  have hv0 (l : ℕ) : 0 ≤ v l z.val := by
    apply EReal.coe_nonneg.mp
    rw [hv l z]
    exact balayage_nonneg p A (ψ l) z
  have hbounded : BddBelow (range fun l => v l z.val) := ⟨0, by
    rintro _ ⟨l, rfl⟩
    exact hv0 l⟩
  have hanti : Antitone (fun l => v l z.val) := by
    intro i j hij
    apply EReal.coe_le_coe_iff.mp
    rw [hv i z, hv j z]
    exact balayage_mono (fun y _ => hψ.2.2.2 y hij) z
  have hlim : Tendsto (fun l => v l z.val) atTop (𝓝 b) :=
    tendsto_atTop_ciInf hanti hbounded
  refine ⟨hlim, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (continuous_coe_real_ereal.continuousAt.tendsto.comp hlim) (Eventually.of_forall fun l => by
        change Internal.continuationReduction p A d z ≤ (v l z.val : EReal)
        rw [hv l z]
        apply balayage_mono _ z
        intro y _
        change d.compactSet.indicator (fun _ => d.height) y ≤ (ψ l).function y
        by_cases hy : y ∈ d.compactSet
        · rw [((hψ.2.2.1 l).2.2.2.2 y).2 hy]
          exact le_of_eq (indicator_of_mem hy _)
        · exact (indicator_of_notMem hy _).trans_le ((ψ l).nonneg y))
  · change (b : EReal) ≤ ⨅ w : _root_.PParabolic.Coefficient.pointwiseMajorants p A d.domain d.bottom (compactObstacle d),
      w.val z.val
    apply le_iInf
    intro w
    let W (y : Space n × ℝ) := min (w.val y) (d.height : EReal)
    let wR (y : Space n × ℝ) := (W y).toReal
    have hW (y : U) : W y ∈ Icc 0 (d.height : EReal) :=
      ⟨le_min (w.property.2 y y.property).1 (EReal.coe_nonneg.mpr d.height_pos.le), min_le_right _ _⟩
    have hwR (y : U) : (wR y : EReal) = W y := Internal.coe_toReal_of_mem_Icc (hW y)
    have hWS : _root_.PParabolic.Coefficient.IsSuperparabolic p A U W := (show _root_.PParabolic.Coefficient.IsSuperparabolic p A U w.val from
      ⟨hU, w.property.1⟩).min hc
    have hbε (ε : ℝ) (hε : 0 < ε) : b ≤ wR z + ε := by
      let V := U ∩ {y | ((d.height - ε : ℝ) : EReal) < W y}
      have hV : IsOpen V := by
        apply isOpen_iff_mem_nhds.mpr
        intro y hy
        have he := hWS.2.1 y hy.1 _ hy.2
        rw [hU.nhdsWithin_eq hy.1] at he
        exact inter_mem (hU.mem_nhds hy.1) he
      have hKV : d.compactSet ⊆ V := by
        intro y hy
        have hyU := cylinder_subset_continuation d.toReferenceCylinder (d.subset hy)
        have hw : (d.height : EReal) ≤ w.val y := by
          simpa only [compactObstacle, indicator_of_mem hy] using (w.property.2 y hyU).2
        refine ⟨hyU, ?_⟩
        change ((d.height - ε : ℝ) : EReal) < min (w.val y) (d.height : EReal)
        rw [min_eq_right hw]
        exact EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)
      obtain ⟨l, hl⟩ := eventually_atTop.mp (eventually_subset_of_outer_family hψ hV hKV)
      let wε : _root_.PParabolic.Coefficient.pointwiseMajorants p A d.domain d.bottom (ψ l) :=
        ⟨fun y => W y + (ε : EReal),
          ((Coefficient.Internal.constantShift p A U hU wR W ε).2.2.2.1.mp hWS).2,
          fun y hy => by
            change 0 ≤ W y + (ε : EReal) ∧ ((ψ l).function y : EReal) ≤ W y + (ε : EReal)
            rw [← hwR ⟨y, hy⟩, ← EReal.coe_add]
            have hnn : 0 ≤ wR y :=
              EReal.coe_nonneg.mp ((hwR ⟨y, hy⟩).trans_ge (hW ⟨y, hy⟩).1)
            have hnn' := add_nonneg hnn hε.le
            refine ⟨EReal.coe_nonneg.mpr hnn', EReal.coe_le_coe_iff.mpr ?_⟩
            by_cases hys : y ∈ tsupport (ψ l).function
            · have hyV : y ∈ V := hl l le_rfl ((hψ.2.2.1 l).2.2.2.1 hys)
              have hh : ((d.height - ε : ℝ) : EReal) < W y := hyV.2
              rw [← hwR ⟨y, hy⟩] at hh
              have hh' := EReal.coe_lt_coe_iff.mp hh
              exact ((hψ.2.2.1 l).2.2.2.2 y).1.trans (by linarith only [hh'])
            · rwa [image_eq_zero_of_notMem_tsupport hys]⟩
      have hbv : b ≤ v l z.val := csInf_le hbounded (mem_range_self l)
      refine hbv.trans (EReal.coe_le_coe_iff.mp ?_)
      rw [hv l z]
      have hmajorant :=
        lowerRegularization_is_lsc_envelope U hU (fun y =>
          ⨅ w : _root_.PParabolic.Coefficient.pointwiseMajorants p A d.domain d.bottom (ψ l), w.val y)
      rw [EReal.coe_add, hwR z]
      exact (hmajorant.2.1 z z.property).trans
        (iInf_le (fun w : _root_.PParabolic.Coefficient.pointwiseMajorants p A d.domain d.bottom (ψ l) => w.val z.val) wε)
    have hbR : b ≤ wR z := by
      apply le_of_forall_sub_le
      intro ε hε
      linarith only [hbε ε hε]
    exact (EReal.coe_le_coe_iff.mpr hbR).trans ((hwR z).trans_le (min_le_left _ _))

/-- Smooth test convergence bounds the masses on compacts and extends to
continuous compact tests. -/
private theorem riesz_convergence_of_smooth {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {U : Set (Space n × ℝ)} {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A U u G) (μ : ℕ → Measure U)
    (hμloc : ∀ l, IsLocallyFiniteMeasure (μ l))
    (hlim : ∀ φ : Analysis.smoothTestSubmodule U,
      Tendsto (fun l => ∫ z : U, φ.val z.val ∂μ l) atTop
        (𝓝 (∫ z in U, weakIntegrand A u G φ z))) :
    ∃ m : Measure U, IsRieszMeasureWith p A U u G m ∧ ConvergesOnCompactTests atTop μ m := by
  let : ∀ l, IsLocallyFiniteMeasure (μ l) := hμloc
  obtain ⟨m, hm, _⟩ := existsUnique_rieszMeasureWith hu
  let : IsLocallyFiniteMeasure m := hm.2.1
  let : m.Regular := hm.2.2.1
  have hmass (K : Set U) (hK : IsCompact K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ l, (μ l).real K ≤ C := by
    obtain ⟨χ, hχ, hχK⟩ :=
      Analysis.Internal.PotentialTheory.exists_smoothTest_cutoff hu.1.isOpen
        (hK.image continuous_subtype_val)
        (by rintro _ ⟨z, _, rfl⟩; exact z.property)
    let g := Analysis.Internal.PotentialTheory.restrictSmoothTest χ
    have hKmass (l : ℕ) : (μ l).real K ≤ ∫ z : U, g z ∂μ l := by
      calc
        (μ l).real K = ∫ z in K, g z ∂μ l := by
          rw [setIntegral_congr_fun hK.measurableSet (g := fun _ => (1 : ℝ))]
          · simp
          · intro z hz
            exact (subset_of_mem_nhdsSet hχK) ⟨z, hz, rfl⟩
        _ ≤ ∫ z : U, g z ∂μ l :=
          integral_mono_measure Measure.restrict_le_self
            (ae_of_all _ fun z => (hχ z.val).1) g.integrable
    obtain ⟨C, hC⟩ := (hlim χ).bddAbove_range
    exact ⟨max C 0, le_max_right _ _, fun l =>
      (hKmass l).trans ((hC (mem_range_self l)).trans (le_max_left _ _))⟩
  have hsmooth (φ : Analysis.smoothTestSubmodule U) :
      Tendsto (fun l => ∫ z : U, φ.val z.val ∂μ l) atTop (𝓝 (∫ z : U, φ.val z.val ∂m)) :=
    (hm.2.2.2 φ) ▸ hlim φ
  have hvague :=
    Analysis.Internal.PotentialTheory.smooth_test_convergence_to_continuous_test
      U hu.1.isOpen μ m hmass hsmooth
  refine ⟨m, hm, ?_⟩
  intro φ hφ hφc
  exact hvague ⟨⟨φ, hφ⟩, hφc⟩

/-- The order bounds for a balayage under the constant height competitor. -/
private theorem bounded_balayage_of_constant {n : ℕ} {p : Exponent} {A : StructureOperator n}
    (d : CapacityDatum n)
    (hc : _root_.PParabolic.Coefficient.IsSuperparabolic p A (continuation d.domain d.bottom) (fun _ => (d.height : EReal)))
    (φ : ObstacleDatum d.domain d.bottom) (hφ : ∀ z, φ.function z ≤ d.height)
    (z : continuation d.domain d.bottom) :
    balayage p A d.domain d.bottom φ z ∈ Icc 0 (d.height : EReal) := by
  refine ⟨balayage_nonneg p A φ z, ?_⟩
  let U := continuation d.domain d.bottom
  have hU := isOpen_continuation d.domain d.bottom
  let a : _root_.PParabolic.Coefficient.pointwiseMajorants p A d.domain d.bottom φ :=
    ⟨fun _ => (d.height : EReal), hc.2, fun y _ =>
      ⟨EReal.coe_nonneg.mpr d.height_pos.le, EReal.coe_le_coe_iff.mpr (hφ y)⟩⟩
  exact ((lowerRegularization_is_lsc_envelope U hU _).2.1 z z.property).trans
    (iInf_le (fun w : _root_.PParabolic.Coefficient.pointwiseMajorants p A d.domain d.bottom φ => w.val z.val) a)

/-- Shrinking continuous outer obstacles recover the compact balayage almost
everywhere and its Riesz measure on compact tests of the reference ray. -/
theorem _root_.PParabolic.Coefficient.Internal.outerObstacleConvergence {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : PParabolic.Coefficient.CapacityDatum n)
    (ψ : ℕ → ObstacleDatum d.domain d.bottom) (N : ℕ → Set (Space n × ℝ))
    (hψ : IsOuterObstacleFamily d ψ N) (hcontinuous : ∀ l, Continuous (ψ l).function)
    (v : ℕ → Space n × ℝ → ℝ) (μ : ℕ → Measure (continuation d.domain d.bottom))
    (hv : ∀ l, IsObstaclePotential p A d.toReferenceCylinder (ψ l) (v l) ∧
      IsRieszMeasure p A _ (v l) (μ l)) :
    ∃ (w : Space n × ℝ → ℝ) (m : Measure (continuation d.domain d.bottom)),
      (∀ z : continuation d.domain d.bottom, (w z.val : EReal) =
        PParabolic.Coefficient.Internal.continuationReduction p A d z) ∧ IsRieszMeasure p A _ w m ∧
      (∀ᵐ z ∂volume.restrict (continuation d.domain d.bottom),
        Tendsto (fun l => v l z) atTop (𝓝 (w z))) ∧ ConvergesOnCompactTests atTop μ m := by
  let U := continuation d.domain d.bottom
  have hU := isOpen_continuation d.domain d.bottom
  have hcont (l : ℕ) : ContinuousOn (v l) U := by
    obtain ⟨_, hg, hgc⟩ := continuousObstacleInterior hn p hp ν Λ ν₁ A
      d.toReferenceCylinder d.height d.height_pos.le (ψ l) (hcontinuous l)
      (fun z => ((hψ.2.2.1 l).2.2.2.2 z).1)
      ((hψ.2.2.1 l).2.2.2.1.trans (hψ.2.2.1 l).2.2.1)
    exact hgc.congr fun y hy =>
      EReal.coe_injective (((hv l).1 ⟨y, hy⟩).trans (hg ⟨y, hy⟩).symm)
  let b := fun y => sInf (range (fun l => v l y))
  have hconstant := (Coefficient.Internal.realConstants hn p hp ν Λ ν₁ A U hU d.height).2.1
  have hbound (l : ℕ) (z : U) : v l z.val ∈ Icc 0 d.height := by
    have hh := bounded_balayage_of_constant d hconstant (ψ l)
      (fun y => ((hψ.2.2.1 l).2.2.2.2 y).1) z
    rw [← (hv l).1 z] at hh
    exact ⟨EReal.coe_nonneg.mp hh.1, EReal.coe_le_coe_iff.mp hh.2⟩
  have hbdd (z : U) : BddBelow (range fun l => v l z.val) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨l, rfl⟩
    exact (hbound l z).1
  let w := Function.extend (Subtype.val : U → Space n × ℝ)
    (fun z => (Internal.continuationReduction p A d z).toReal) (fun _ => 0)
  have hw (z : U) : (w z.val : EReal) = Internal.continuationReduction p A d z := by
    have he := Subtype.val_injective.extend_apply
      (fun z => (Internal.continuationReduction p A d z).toReal) (fun _ => 0) z
    change w z.val = (Internal.continuationReduction p A d z).toReal at he
    rw [he]
    exact Internal.coe_toReal_of_mem_Icc (bounded_balayage_of_constant d hconstant (compactObstacle d)
      (indicator_le_self' (fun _ _ => d.height_pos.le)) z)
  have hs := outer_reduction_squeeze d ψ N hψ v (fun l => (hv l).1) hconstant
  have hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun l => v l z) atTop (𝓝 (b z)) :=
    (ae_restrict_mem hU.measurableSet).mono fun z hz => (hs ⟨z, hz⟩).1
  have hb : ∀ᵐ z ∂volume.restrict U, 0 ≤ b z :=
    (ae_restrict_mem hU.measurableSet).mono fun z hz => le_csInf (range_nonempty _) (by
      rintro _ ⟨l, rfl⟩
      exact (hbound l ⟨z, hz⟩).1)
  choose G hG using fun l => (hv l).2
  obtain ⟨H, hH, htests⟩ := bounded_riesz_pairing_limit_ae hn p (ν := ν) (Λ := Λ) A
    hU d.height v G μ hG (fun l z hz => hbound l ⟨z, hz⟩) b hlim
  have hfloor (z : Space n × ℝ) (_ : z ∈ U) :
      ∃ (s : Set (Space n × ℝ)) (m : ℝ), s ∈ 𝓝 z ∧
        ∀ᵐ y ∂volume.restrict (U ∩ s), m ≤ b y :=
    ⟨univ, 0, univ_mem, by simpa only [inter_univ] using hb⟩
  have hcanon := Coefficient.Internal.kuusiCanonicalFull p ν Λ A (hp.isEnergyExponent hn p)
    U hU b ⟨H, hH⟩ hfloor
  -- Continuity bounds the essential lower envelope by every outer potential.
  -- Lower semicontinuity then bounds it by the regularized compact reduction.
  let s := Function.extend (Subtype.val : U → Space n × ℝ) (essLiminf U b) (fun _ => 0)
  have hext (z : U) : s z.val = essLiminf U b z :=
    Subtype.val_injective.extend_apply _ _ z
  have hsLsc : LowerSemicontinuousOn s U :=
    lowerSemicontinuous_restrict_iff.mp
      (show LowerSemicontinuous (fun z : U => s z.val) by
        simpa only [hext] using hcanon.1)
  have hbelow (l : ℕ) : b ≤ᵐ[volume.restrict U] v l :=
    (ae_restrict_mem hU.measurableSet).mono fun z hz => csInf_le (hbdd ⟨z, hz⟩) (mem_range_self l)
  have hsbelow (z : U) : s z.val ≤ (b z.val : EReal) := by
    rw [hext]
    apply le_of_forall_lt
    intro E hE
    obtain ⟨a, hEa, ha⟩ := EReal.exists_between_coe_real hE
    refine hEa.trans_le (EReal.coe_le_coe_iff.mpr (le_csInf (range_nonempty _) ?_))
    rintro _ ⟨l, rfl⟩
    have hessential := Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt U hU
      (v l) z ((hcont l).continuousAt (hU.mem_nhds z.property))
    exact EReal.coe_le_coe_iff.mp (ha.le.trans
      ((Analysis.LocalEnergy.Singular.Lower.essLiminf_mono_ae U (hbelow l) z).trans_eq hessential))
  have hcanonBound (z : U) : essLiminf U b z ≤ Internal.continuationReduction p A d z := by
    rw [← hext]
    exact (lowerRegularization_is_lsc_envelope U hU
      (Internal.pointwiseReduction p A U (compactObstacle d).function)).2.2 s hsLsc
        (fun y hy => (hsbelow ⟨y, hy⟩).trans (hs ⟨y, hy⟩).2.2) z z.property
  have heq : b =ᵐ[volume.restrict U] w := by
    filter_upwards [hcanon.2, ae_restrict_mem hU.measurableSet] with z hz hzU
    let x : U := ⟨z, hzU⟩
    apply EReal.coe_injective
    rw [hw x]
    exact le_antisymm
      ((hz hzU).symm.trans_le (hcanonBound x))
      (hs x).2.1
  have hmeasure (φ : Analysis.smoothTestSubmodule U) :
      Tendsto (fun l => ∫ z : U, φ.val z.val ∂μ l) atTop
        (𝓝 (∫ z in U, weakIntegrand A b H φ z)) := by
    have he (l : ℕ) :
        (∫ z in U, weakIntegrand A (v l) (G l) φ z) = ∫ z : U, φ.val z.val ∂μ l :=
      (hG l).2.2.2 φ
    have ht : Tendsto (fun l => ∫ z in U, weakIntegrand A (v l) (G l) φ z)
        atTop (𝓝 (∫ z in U, weakIntegrand A b H φ z)) := htests φ
    simpa only [he] using ht
  obtain ⟨m, hm, hconv⟩ := riesz_convergence_of_smooth hH μ (fun l => (hG l).2.1) hmeasure
  refine ⟨w, m, hw, ⟨H, hm.congr_value heq⟩, ?_, hconv⟩
  filter_upwards [hlim, heq] with z hz he
  exact he ▸ hz

end PParabolic.Coefficient.Internal
