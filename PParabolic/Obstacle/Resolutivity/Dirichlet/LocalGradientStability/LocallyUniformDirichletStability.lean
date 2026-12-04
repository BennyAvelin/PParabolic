/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Analysis.ConjugateExponent
import PParabolic.Equation.Weak.RawOpen
import PParabolic.Regularity.Continuity.HomogeneousRegularity.Predicate
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.GradientCauchy
import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.LimitEquation
import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Obstacle.Resolutivity.Regularity.PairwiseCutoffDefect
import Mathlib.MeasureTheory.Measure.Prod
import PParabolic.Obstacle.Reduction.BoundedReduction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

public section
noncomputable section
open Set MeasureTheory Filter Topology Wiener Wiener.LocalEnergy.Weak
  Wiener.Resolutivity Wiener.Resolutivity.Argument
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Argument

private theorem dd51_closed_cylinder {n : ℕ} {D : Set (PParabolic.Space n)}
    {a c : ℝ} (hac : a < c) :
    closure (PParabolic.spaceTimeCylinder D a c) = closure D ×ˢ Icc a c := by
  rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hac.ne]

private theorem dd51_buffer_cylinder {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) {D : Set (PParabolic.Space n)} (_hD : IsOpen D)
    {a c : ℝ} (hac : a < c)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder D a c)))
    (hsub : closure (PParabolic.spaceTimeCylinder D a c) ⊆ U) :
    ∃ D' : Set (PParabolic.Space n), ∃ a' c' : ℝ,
      IsOpen D' ∧ IsCompact (closure D') ∧ a' < a ∧ c < c' ∧
      IsCompact (closure (PParabolic.spaceTimeCylinder D' a' c')) ∧
      closure (PParabolic.spaceTimeCylinder D' a' c') ⊆ U ∧
      closure (PParabolic.spaceTimeCylinder D a c) ⊆ PParabolic.spaceTimeCylinder D' a' c' := by
  have hclosed := dd51_closed_cylinder (D := D) hac
  have hDcompact : IsCompact (closure D) := by
    have h := hcompact.image continuous_fst
    rw [hclosed, Set.fst_image_prod _ (nonempty_Icc.mpr hac.le)] at h
    exact h
  let K := closure (PParabolic.spaceTimeCylinder D a c)
  obtain ⟨δ, hδ, hδU⟩ := hcompact.exists_cthickening_subset_open hU hsub
  let ε := δ / 4
  let D' := Metric.thickening ε (closure D)
  let a' := a - ε
  let c' := c + ε
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hac' : a' < c' := by dsimp [a', c']; linarith
  have hclosed' : closure (PParabolic.spaceTimeCylinder D' a' c') = closure D' ×ˢ Icc a' c' :=
    dd51_closed_cylinder (D := D') hac'
  have hD'open : IsOpen D' := Metric.isOpen_thickening
  have hD'closure : closure D' ⊆ Metric.cthickening ε (closure D) := by
    dsimp [D']
    exact Metric.closure_thickening_subset_cthickening _ _
  have hD'compact : IsCompact (closure D') :=
    hDcompact.cthickening.of_isClosed_subset isClosed_closure hD'closure
  have hKsubO' : closure (PParabolic.spaceTimeCylinder D' a' c') ⊆ U := by
    rw [hclosed']
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have hxct : x ∈ Metric.cthickening ε (closure D) := hD'closure hx
    have hxinf : Metric.infEDist x (closure D) ≤ ENNReal.ofReal ε :=
      Metric.mem_cthickening_iff.mp hxct
    have hxinf' : Metric.infEDist x (closure D) < ENNReal.ofReal (δ / 2) := by
      dsimp [ε] at hxinf ⊢
      calc
        Metric.infEDist x (closure D) ≤ ENNReal.ofReal (δ / 4) := hxinf
        _ < ENNReal.ofReal (δ / 2) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < δ / 2)).mpr
            (by linarith)
    obtain ⟨x₀, hx₀, hxedist⟩ := Metric.infEDist_lt_iff.mp hxinf'
    have hxdist : dist x x₀ < δ / 2 := by
      rw [edist_dist] at hxedist
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < δ / 2)).mp hxedist
    let t₀ : ℝ := if t < a then a else if c < t then c else t
    have ht₀ : t₀ ∈ Icc a c := by
      dsimp [t₀]
      split_ifs with hta hct
      · exact ⟨le_rfl, hac.le⟩
      · exact ⟨hac.le, le_rfl⟩
      · exact ⟨le_of_not_gt hta, le_of_not_gt hct⟩
    have htdist : dist t t₀ ≤ ε := by
      dsimp [t₀]
      by_cases hta : t < a
      · rw [if_pos hta, Real.dist_eq, abs_of_neg (by linarith : t-a < 0)]
        dsimp [ε]
        have hlow : a - δ / 4 ≤ t := by simpa [a'] using ht.1
        linarith
      · by_cases hct : c < t
        · rw [if_neg hta, if_pos hct, Real.dist_eq, abs_of_pos (by linarith : 0 < t-c)]
          dsimp [ε]
          have hup : t ≤ c + δ / 4 := by simpa [c'] using ht.2
          linarith
        · rw [if_neg hta, if_neg hct]
          simpa only [dist_self] using hε.le
    have hpoint : (x₀,t₀) ∈ K := by
      change (x₀,t₀) ∈ closure (PParabolic.spaceTimeCylinder D a c)
      rw [hclosed]
      exact ⟨hx₀, ht₀⟩
    have hdist : dist (x,t) (x₀,t₀) ≤ δ := by
      rw [Prod.dist_eq]
      exact (max_le_iff.mpr ⟨hxdist.le.trans (by linarith [hδ]),
        htdist.trans (by dsimp [ε]; linarith)⟩)
    exact hδU (Metric.mem_cthickening_of_dist_le (x,t) (x₀,t₀) δ K hpoint hdist)
  refine ⟨D', a', c', hD'open, hD'compact, ?_, ?_, ?_, hKsubO', ?_⟩
  · dsimp [a', ε]; linarith [hδ]
  · dsimp [c', ε]; linarith [hδ]
  · rw [hclosed']
    exact hD'compact.prod isCompact_Icc
  · rw [hclosed]
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change x ∈ Metric.thickening ε (closure D) ∧ t ∈ Ioo a' c'
    refine ⟨Metric.self_subset_thickening hε _ hx, ?_⟩
    constructor <;> (dsimp [a', c', ε]; linarith [ht.1, ht.2])

private theorem dd51_enlarge_times {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) {D : Set (PParabolic.Space n)}
    {a c : ℝ} (hac : a < c)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder D a c)))
    (hsub : closure (PParabolic.spaceTimeCylinder D a c) ⊆ U) :
    ∃ b T : ℝ, b < a ∧ c < T ∧
      IsCompact (closure (PParabolic.spaceTimeCylinder D b T)) ∧
      closure (PParabolic.spaceTimeCylinder D b T) ⊆ U ∧ Icc a c ⊆ Ioo b T := by
  have hclosed := dd51_closed_cylinder (D := D) hac
  have hDcompact : IsCompact (closure D) := by
    have h := hcompact.image continuous_fst
    rw [hclosed, Set.fst_image_prod _ (nonempty_Icc.mpr hac.le)] at h
    exact h
  let K := closure (PParabolic.spaceTimeCylinder D a c)
  obtain ⟨δ, hδ, hδU⟩ := hcompact.exists_cthickening_subset_open hU hsub
  let b := a - δ / 2
  let T := c + δ / 2
  have hbt : b < T := by dsimp [b, T]; linarith
  have hclosed' : closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Icc b T :=
    dd51_closed_cylinder (D := D) hbt
  refine ⟨b, T, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [b]; linarith
  · dsimp [T]; linarith
  · rw [hclosed']
    exact hDcompact.prod isCompact_Icc
  · rw [hclosed']
    rintro ⟨x,t⟩ ⟨hx,hbt'⟩
    let s : ℝ := if t < a then a else if c < t then c else t
    have hs : s ∈ Icc a c := by
      dsimp [s]
      split_ifs with hta hct
      · exact ⟨le_rfl, hac.le⟩
      · exact ⟨hac.le, le_rfl⟩
      · exact ⟨le_of_not_gt hta, le_of_not_gt hct⟩
    have hpoint : (x,s) ∈ K := by
      change (x,s) ∈ closure (PParabolic.spaceTimeCylinder D a c)
      rw [hclosed]
      exact ⟨hx, hs⟩
    have htime : |t-s| ≤ δ / 2 := by
      by_cases hta : t < a
      · have hlow : a - δ / 2 ≤ t := by simpa [b] using hbt'.1
        have hsmall : a - t ≤ δ / 2 := by linarith
        have hneg : t-a ≤ 0 := by linarith
        rw [show s = a by simp [s, hta]]
        rw [abs_of_nonpos hneg]
        linarith
      · by_cases hct : c < t
        · have hup : t ≤ c + δ / 2 := by simpa [T] using hbt'.2
          have hsmall : t - c ≤ δ / 2 := by linarith
          have hnonneg : 0 ≤ t-c := by linarith
          rw [show s = c by simp [s, hta, hct]]
          rw [abs_of_nonneg hnonneg]
          exact hsmall
        · have hta' : a ≤ t := le_of_not_gt hta
          have hct' : t ≤ c := le_of_not_gt hct
          simp [s, hta, hct]
          positivity
    have hd : dist (x,t) (x,s) ≤ δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact (max_le_iff.mpr ⟨by positivity, htime.trans (by linarith)⟩)
    exact hδU (Metric.mem_cthickening_of_dist_le (x,t) (x,s) δ K hpoint hd)
  · intro t ht
    exact ⟨by dsimp [b]; linarith [ht.1], by dsimp [T]; linarith [ht.2]⟩

private theorem dd51_energy_gradient_eq_on_subset {n : ℕ} (p : PParabolic.Exponent)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) {b T : ℝ} (_hbt : b < T)
    (_hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    {u : PParabolic.Space n × ℝ → ℝ} {G₁ G₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE₁ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T u G₁) (hE₂ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T u G₂)
    {K : Set (PParabolic.Space n × ℝ)} (_hK : IsCompact K)
    (hKsub : K ⊆ PParabolic.spaceTimeCylinder B b T) :
    G₁ =ᵐ[volume.restrict K] G₂ := by
  have huniq := PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique p hB hB
    u G₁ G₂ hE₁ hE₂
  have hAEcyl : G₁ =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T] G₂ := by
    simpa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, max_self, min_self, Set.inter_self] using huniq.1
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B b T = volume.restrict (PParabolic.spaceTimeCylinder B b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    rfl
  have hAE : G₁ =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder B b T)] G₂ := by
    rw [← hmeasure]
    exact hAEcyl
  exact hAE.filter_mono (ae_mono (Measure.restrict_mono hKsub le_rfl))

private theorem dd51_tendsto_eLpNorm_congr {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {q : ℝ≥0∞}
    (f g : ℕ → α → E)
    (hfg : ∀ j, f j =ᵐ[μ] g j)
    (hlim : Tendsto (fun j => eLpNorm (f j) q μ) atTop (𝓝 0)) :
    Tendsto (fun j => eLpNorm (g j) q μ) atTop (𝓝 0) := by
  have hEq : (fun j => eLpNorm (g j) q μ) =ᶠ[atTop]
      (fun j => eLpNorm (f j) q μ) := by
    filter_upwards [Filter.Eventually.of_forall hfg] with j hj
    exact eLpNorm_congr_ae hj.symm
  exact Filter.Tendsto.congr' hEq.symm hlim

private theorem dd51_local_limit_on_cylinder {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) (hM : 0 ≤ M) (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, PParabolic.IsWeakSolution p U (u j))
    (hbound : ∀ j, ∀ᵐ z ∂volume.restrict U, ‖u j z‖ ≤ M)
    (v : PParabolic.Space n × ℝ → ℝ)
    (huniform : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn u v atTop K)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j))
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a c : ℝ} (hac : a < c)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder D a c)))
    (hsubset : closure (PParabolic.spaceTimeCylinder D a c) ⊆ U) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      ∃ D' : Set (PParabolic.Space n), ∃ a' c' : ℝ,
        IsOpen D' ∧ a' < c' ∧
        closure (PParabolic.spaceTimeCylinder D a c) ⊆ PParabolic.spaceTimeCylinder D' a' c' ∧
        PParabolic.spaceTimeCylinder D' a' c' ⊆ U ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder D' a' c') v H ∧
      (∀ K, IsCompact K → K ⊆ closure (PParabolic.spaceTimeCylinder D a c) →
        MemLp H p.q (volume.restrict K) ∧
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q
          (volume.restrict K)) atTop (𝓝 0)) ∧
      (∀ K, IsCompact K → K ⊆ closure (PParabolic.spaceTimeCylinder D a c) →
        Tendsto (fun j => eLpNorm
          (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) p.dual.q
            (volume.restrict K)) atTop (𝓝 0)) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val)
          (volume.restrict (tsupport φ.val)) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z
          ∂volume.restrict (PParabolic.spaceTimeCylinder D a c)) = 0) := by
  obtain ⟨D₁, a₁, c₁, hD₁, hD₁compact, ha₁, hc₁, hC₁compact,
    hC₁U, hCinside₁⟩ := dd51_buffer_cylinder hU hD hac hcompact hsubset
  have ha₁c₁ : a₁ < c₁ := lt_trans ha₁ (lt_trans hac hc₁)
  obtain ⟨B, b, T, hB, hBcompact, hb, hT, hC₂compact, hC₂U,
    hC₁inside₂⟩ := dd51_buffer_cylinder hU hD₁ ha₁c₁
      hC₁compact hC₁U
  have hbt : b < T := lt_trans hb (lt_trans ha₁c₁ hT)
  have hBbounded : Bornology.IsBounded B := hBcompact.isBounded.subset subset_closure
  have hDB : closure D₁ ⊆ B := by
    intro x hx
    have hxPair : (x, a₁) ∈ closure (PParabolic.spaceTimeCylinder D₁ a₁ c₁) := by
      rw [dd51_closed_cylinder (D := D₁) ha₁c₁]
      exact ⟨hx, ⟨le_rfl, le_of_lt (lt_trans ha₁ (lt_trans hac hc₁))⟩⟩
    have hxOpen := hC₁inside₂ hxPair
    exact hxOpen.1
  have hI : Icc a₁ c₁ ⊆ Ioo b T := by
    intro t ht
    exact ⟨lt_of_lt_of_le hb ht.1, lt_of_le_of_lt ht.2 hT⟩
  have hchild := PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_limit_equation_on_compact_cylinder hn p hU M hM u hu
    hbound v huniform hB hBbounded hbt hC₂compact hC₂U
    hD₁ hD₁compact hDB ha₁c₁ hI
  rcases hchild with ⟨G', hfamily, _hCauchy, _huLp, _hvLp, _hvalue, hH⟩
  rcases hH with ⟨H, _hHm, hHenergy, hHgrad, hHflux, hHequation⟩
  have hOsubset : PParabolic.spaceTimeCylinder D₁ a₁ c₁ ⊆ PParabolic.spaceTimeCylinder B b T :=
    subset_closure.trans hC₁inside₂
  have hKsubset (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
      (hKO : K ⊆ PParabolic.spaceTimeCylinder D₁ a₁ c₁) : K ⊆ PParabolic.spaceTimeCylinder B b T := hKO.trans hOsubset
  have hgrad (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
      (hKO : K ⊆ PParabolic.spaceTimeCylinder D₁ a₁ c₁) :
      MemLp H p.q (volume.restrict K) ∧
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q
          (volume.restrict K)) atTop (𝓝 0) := by
    obtain ⟨hHK, hG'lim⟩ := hHgrad K hK hKO
    have hG'eq j : G' j =ᵐ[volume.restrict K] G j := by
      have hE' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T (u j) (G' j) := (hfamily j).2.2
      have hGenergy := (hG j).2
      have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T (u j) (G j) :=
        hGenergy B hB b T hbt hC₂compact hC₂U
      exact dd51_energy_gradient_eq_on_subset p hB hbt hC₂compact hE' hE hK
        (hKsubset K hK hKO)
    have hfun (j : ℕ) : (fun z => G' j z-H z) =ᵐ[volume.restrict K]
        (fun z => G j z-H z) := by
      filter_upwards [hG'eq j] with z hz
      simp [hz]
    exact ⟨hHK, dd51_tendsto_eLpNorm_congr
      (fun j z => G' j z-H z) (fun j z => G j z-H z) hfun hG'lim⟩
  have hflux (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
      (hKO : K ⊆ PParabolic.spaceTimeCylinder D₁ a₁ c₁) :
      Tendsto (fun j => eLpNorm
        (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) p.dual.q
          (volume.restrict K)) atTop (𝓝 0) := by
    have hG'eq j : G' j =ᵐ[volume.restrict K] G j := by
      have hE' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T (u j) (G' j) := (hfamily j).2.2
      have hGenergy := (hG j).2
      have hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T (u j) (G j) :=
        hGenergy B hB b T hbt hC₂compact hC₂U
      exact dd51_energy_gradient_eq_on_subset p hB hbt hC₂compact hE' hE hK
        (hKsubset K hK hKO)
    have hfluxEq (j : ℕ) :
        (fun z => PParabolic.Equation.pFlux p (G' j z)-PParabolic.Equation.pFlux p (H z)) =ᵐ[volume.restrict K]
          (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) := by
      filter_upwards [hG'eq j] with z hz
      simp [hz]
    exact dd51_tendsto_eLpNorm_congr
      (fun j z => PParabolic.Equation.pFlux p (G' j z)-PParabolic.Equation.pFlux p (H z))
      (fun j z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) hfluxEq (hHflux K hK hKO)
  have htarget : closure (PParabolic.spaceTimeCylinder D a c) ⊆ PParabolic.spaceTimeCylinder D₁ a₁ c₁ := hCinside₁
  have hsubset' : PParabolic.spaceTimeCylinder D a c ⊆ PParabolic.spaceTimeCylinder D₁ a₁ c₁ :=
    subset_closure.trans htarget
  have hEquation : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a c),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val)
        (volume.restrict (tsupport φ.val)) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z
        ∂volume.restrict (PParabolic.spaceTimeCylinder D a c)) = 0 := by
    intro φ
    let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D₁ a₁ c₁) :=
      ⟨φ.val, φ.property.1, φ.property.2.1,
        φ.property.2.2.trans hsubset'⟩
    have hψsupport : tsupport φ.val ⊆ PParabolic.spaceTimeCylinder D a c := φ.property.2.2
    have hEq := hHequation ψ
    have hsmall : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z
        ∂volume.restrict (PParabolic.spaceTimeCylinder D a c)) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p v H φ.val
        (fun hm => hz (hψsupport hm))
    have hlarge : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z
        ∂volume.restrict (PParabolic.spaceTimeCylinder D₁ a₁ c₁)) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p v H φ.val
        (fun hm => hz ((hψsupport.trans hsubset') hm))
    refine ⟨hEq.1, ?_⟩
    calc
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z
          ∂volume.restrict (PParabolic.spaceTimeCylinder D a c)) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z ∂volume := hsmall
      _ = (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ.val z
          ∂volume.restrict (PParabolic.spaceTimeCylinder D₁ a₁ c₁)) := hlarge.symm
      _ = 0 := hEq.2
  exact ⟨H, D₁, a₁, c₁, hD₁, ha₁c₁, htarget,
    subset_closure.trans hC₁U, hHenergy,
    fun K hK hKO => hgrad K hK (hKO.trans htarget),
    fun K hK hKO => hflux K hK (hKO.trans htarget), hEquation⟩

private theorem dd51_limit_has_local_bochner {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) (hM : 0 ≤ M) (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, PParabolic.IsWeakSolution p U (u j))
    (hbound : ∀ j, ∀ᵐ z ∂volume.restrict U, ‖u j z‖ ≤ M)
    (v : PParabolic.Space n × ℝ → ℝ)
    (huniform : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn u v atTop K)
    (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : ∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j)) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U v := by
  have hpoint (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      Tendsto (fun j => u j z) atTop (𝓝 (v z)) := by
    have hs : IsCompact ({z} : Set (PParabolic.Space n × ℝ)) := isCompact_singleton
    have hsu : ({z} : Set (PParabolic.Space n × ℝ)) ⊆ U :=
      Set.singleton_subset_iff.mpr hz
    have h := Metric.tendstoUniformlyOn_iff.mp (huniform {z} hs hsu)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h ε hε] with j hj
    have hj' : dist (u j z) (v z) < ε := by
      simpa only [dist_comm] using hj z (Set.mem_singleton z)
    exact hj'
  have hvmeas : AEStronglyMeasurable v (volume.restrict U) := by
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (fun j => (hu j).1.1)
    apply (ae_restrict_iff' hU.measurableSet).2
    filter_upwards [] with z hz
    exact hpoint z hz
  refine ⟨hvmeas, ?_⟩
  intro D hD a c hac hcompact hsubset
  obtain ⟨_H, D', a', c', hD', hac', hbuffer, _hD'U, hRaw, _hgrad,
    _hflux, _hequation⟩ := dd51_local_limit_on_cylinder hn p hU M hM u hu
      hbound v huniform G hG hD hac hcompact hsubset
  exact hRaw.hasLocalBochnerSobolev |>.2 D hD a c hac hcompact hbuffer

private theorem dd51_weak_solution_of_local_cover {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (v : PParabolic.Space n × ℝ → ℝ)
    (hLocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U v)
    (C : ℕ → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hCU : ∀ i, C i ⊆ U)
    (hcover : U ⊆ ⋃ i, C i)
    (H : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : ∀ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (C i) v (H i) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (C i),
        (∫ y in C i, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (H i) φ y) = 0) :
    ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSolution p U v ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U v J := by
  classical
  obtain ⟨J, hJm, hJE, _, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU v hLocal
  have hJ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U v J :=
    ⟨hJm, fun D hD a b hab hc hs => (hJE D hD a b hab hc hs).1⟩
  refine ⟨J, ⟨hLocal, J, hJ, ?_⟩, hJ⟩
  intro φ
  have hcvr : tsupport φ.val ⊆ ⋃ i, C i := φ.property.2.2.trans hcover
  obtain ⟨s, hs⟩ := φ.property.2.1.elim_finite_subcover C hC hcvr
  let I := {i : ℕ // i ∈ s}
  let : Fintype I := inferInstanceAs (Fintype {i : ℕ // i ∈ s})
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
  have hψ (i : I) : ContDiff ℝ (⊤ : ℕ∞) (ψ i) :=
    (hχ i).mul φ.property.1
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
  have hJlocal (i : I) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (C i.val) v J := by
    refine ⟨hJ.1.mono_measure (Measure.restrict_mono (hCU i.val) le_rfl), ?_⟩
    intro D hD a b hab hc hsD
    exact hJ.2 D hD a b hab hc (hsD.trans (hCU i.val))
  have hEq (i : I) : J =ᵐ[volume.restrict (C i.val)] H i.val := by
    obtain ⟨K, hKm, hKE, _, hUniq⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p (hC i.val) v
        (hlocal i.val).1.hasLocalBochnerSobolev
    have hJ' := hUniq J (hJlocal i).1 (hJlocal i).2
    have hH' := hUniq (H i.val) (hlocal i.val).1.2.1
      (hlocal i.val).1.hasCoherentSpatialGradient.2
    exact hJ'.1.symm.trans hH'.1
  have hpart (i : I) : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v J (ψ i)) volume ∧
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v J (ψ i) y ∂volume) = 0 := by
    let Ψ : PParabolic.Analysis.smoothTestSubmodule (C i.val) := ⟨ψ i, hψ i, hcψ i, hsψ i⟩
    have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v J (ψ i) =ᵐ[volume.restrict (C i.val)]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (H i.val) (ψ i) := by
      filter_upwards [hEq i] with y hy
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
    have hi := (hlocal i.val).1.integrable_weakIntegrand (hC i.val) Ψ
    have hiJ : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v J (ψ i))
        (volume.restrict (C i.val)) := hi.congr heq.symm
    have hsupp : Function.support (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v J (ψ i)) ⊆ C i.val := by
      intro y hy
      by_contra hn
      exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p v J (ψ i)
        (fun hh => hn (hsψ i hh)))
    refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).mp hiJ, ?_⟩
    have hlocalEq :
        (∫ y in C i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v J (ψ i) y) =
          ∫ y in C i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v (H i.val) (ψ i) y :=
      integral_congr_ae heq
    have hglobalEq :
        (∫ y in C i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v J (ψ i) y) =
          ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v J (ψ i) y ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p v J (ψ i)
        (fun hh => hy (hsψ i hh))
    rw [← hglobalEq, hlocalEq]
    exact hlocal i.val |>.2 Ψ
  have hglobal : (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v J φ.val y) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v J φ.val y ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p v J φ.val
      (fun hh => hy (φ.property.2.2 hh))
  rw [hglobal, ← hsum, PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_sum_test p v J ψ
      (fun i => (hψ i).of_le (by simp)),
    integral_finsetSum _ (fun i _ => (hpart i).1)]
  exact Finset.sum_eq_zero (fun i _ => (hpart i).2)

/-- Local uniform stability on the original open set. The family `G`
is selected once from the original weak solutions; `H` is the coherent weak
gradient of the actual supplied limit function. Both strong convergences hold
on every compactly contained closed product cylinder. -/
theorem _root_.PParabolic.dirichlet_locallyUniform_stability {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) (hM : 0 ≤ M) (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, PParabolic.IsWeakSolution p U (u j))
    (hbound : ∀ j, ∀ᵐ z ∂volume.restrict U, ‖u j z‖ ≤ M)
    (v : PParabolic.Space n × ℝ → ℝ)
    (huniform : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn u v atTop K) :
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j)) ∧
      PParabolic.IsWeakSolution p U v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U v H ∧
      ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
        (_hDc : IsCompact (closure D)) (a c : ℝ) (_hac : a < c),
        IsCompact (closure (PParabolic.spaceTimeCylinder D a c)) →
        closure (PParabolic.spaceTimeCylinder D a c) ⊆ U →
        Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q
          (volume.restrict (closure (PParabolic.spaceTimeCylinder D a c)))) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm
          (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) p.dual.q
          (volume.restrict (closure (PParabolic.spaceTimeCylinder D a c)))) atTop (𝓝 0) := by
  classical
  have hrawExists (j : ℕ) : ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (u j) G :=
    PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU (u j) (hu j)
  choose G hGraw using hrawExists
  have hG (j : ℕ) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j) :=
    (hGraw j).1.hasCoherentSpatialGradient
  have hLocal := Wiener.Resolutivity.Argument.dd51_limit_has_local_bochner hn p hU M hM u hu hbound
    v huniform G hG
  obtain ⟨D, b, T, hCprops, hcover⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.DR101_countable_product_cylinder_cover hU
  let C : ℕ → Set (PParabolic.Space n × ℝ) := fun i => PParabolic.spaceTimeCylinder (D i) (b i) (T i)
  have hCopen (i : ℕ) : IsOpen (C i) := (hCprops i).1.prod isOpen_Ioo
  have hCU (i : ℕ) : C i ⊆ U := subset_closure.trans (hCprops i).2.2.2
  have hlocal_exists (i : ℕ) : ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (C i) v H ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (C i),
        (∫ z in C i, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ z) = 0 := by
    obtain ⟨H, D', a', c', _hD', _hac', hbuffer, _hD'U, hRaw, _hgrad,
      _hflux, hEq⟩ := Wiener.Resolutivity.Argument.dd51_local_limit_on_cylinder hn p hU M hM u hu
        hbound v huniform G hG (hCprops i).1 (hCprops i).2.1
        (hCprops i).2.2.1 (hCprops i).2.2.2
    have hRawC : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (C i) v H :=
      PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_raw_energy_restrict p (subset_closure.trans hbuffer)
        hRaw.1 hRaw.hasCoherentSpatialGradient
    exact ⟨H, hRawC, fun φ => (hEq φ).2⟩
  choose Hlocal hlocal using hlocal_exists
  have hcover' : U ⊆ ⋃ i, C i := by
    intro z hz
    obtain ⟨i, hi⟩ := hcover z hz
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨H, hSolution, hHcoh⟩ := Wiener.Resolutivity.Argument.dd51_weak_solution_of_local_cover p hU v
    hLocal C hCopen hCU hcover' Hlocal hlocal
  have hConvergence
      (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsCompact (closure D))
      (a c : ℝ) (hac : a < c)
      (hQc : IsCompact (closure (PParabolic.spaceTimeCylinder D a c)))
      (hQU : closure (PParabolic.spaceTimeCylinder D a c) ⊆ U) :
      Tendsto (fun j => eLpNorm (fun z => G j z-H z) p.q
        (volume.restrict (closure (PParabolic.spaceTimeCylinder D a c)))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm
        (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) p.dual.q
        (volume.restrict (closure (PParabolic.spaceTimeCylinder D a c)))) atTop (𝓝 0) := by
    obtain ⟨Hloc, D', a', c', hD', hac', hbuffer, hbufferU,
      hRaw, hgrad, hflux, _hEquation⟩ :=
        Wiener.Resolutivity.Argument.dd51_local_limit_on_cylinder hn p hU M hM u hu hbound v huniform G hG
          hD hac hQc hQU
    let O := PParabolic.spaceTimeCylinder D' a' c'
    have hOopen : IsOpen O := hD'.prod isOpen_Ioo
    obtain ⟨J, hJm, hJE, _, huniq⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hOopen v
        hRaw.hasLocalBochnerSobolev
    have hHmeas : AEStronglyMeasurable H (volume.restrict O) :=
      hHcoh.1.mono_measure (Measure.restrict_mono hbufferU le_rfl)
    have hHenergy : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p O v H := by
      refine ⟨hHmeas, ?_⟩
      intro E hE a₀ c₀ ha₀c₀ hc hs
      exact hHcoh.2 E hE a₀ c₀ ha₀c₀ hc (hs.trans hbufferU)
    have hJH := huniq H hHmeas hHenergy.2
    have hJloc := huniq Hloc hRaw.2.1 hRaw.hasCoherentSpatialGradient.2
    have hlocGlobal : Hloc =ᵐ[volume.restrict O] H := hJloc.1.symm.trans hJH.1
    have hlocGlobalQ : Hloc =ᵐ[volume.restrict (closure (PParabolic.spaceTimeCylinder D a c))] H :=
      hlocGlobal.filter_mono (ae_mono (Measure.restrict_mono hbuffer le_rfl))
    have hgradlocal := hgrad (closure (PParabolic.spaceTimeCylinder D a c)) hQc subset_rfl
    have hgradEq (j : ℕ) :
        (fun z => G j z-Hloc z) =ᵐ[volume.restrict (closure (PParabolic.spaceTimeCylinder D a c))]
          (fun z => G j z-H z) := by
      filter_upwards [hlocGlobalQ] with z hz
      simp [hz]
    have hfluxEq (j : ℕ) :
        (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (Hloc z)) =ᵐ[
          volume.restrict (closure (PParabolic.spaceTimeCylinder D a c))]
          (fun z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) := by
      filter_upwards [hlocGlobalQ] with z hz
      simp [hz]
    exact ⟨Wiener.Resolutivity.Argument.dd51_tendsto_eLpNorm_congr
        (fun j z => G j z-Hloc z) (fun j z => G j z-H z) hgradEq hgradlocal.2,
      Wiener.Resolutivity.Argument.dd51_tendsto_eLpNorm_congr
        (fun j z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (Hloc z))
        (fun j z => PParabolic.Equation.pFlux p (G j z)-PParabolic.Equation.pFlux p (H z)) hfluxEq
        (hflux (closure (PParabolic.spaceTimeCylinder D a c)) hQc subset_rfl)⟩
  exact ⟨G, H, hG, hSolution, hHcoh,
    fun D _hD _hDc a c _hac hQc hQU => hConvergence D _hD _hDc a c _hac hQc hQU⟩
