/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Regularity.Degenerate.Necessity.ForcedFlux
public import PParabolic.Regularity.Degenerate.InteriorContinuity
public import PParabolic.Boundary.Necessity.GrowthShortTime
public import PParabolic.Boundary.Necessity.ForcedWaitingVanishing
public import PParabolic.Equation.API.WeakForcedSolution
import PParabolic.Regularity.Continuity.RepresentativeOverlap
import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction
import PParabolic.Regularity.Continuity.ShortTime.ExistsForcedWaitingRepresentative.SourceNormalization
import PParabolic.Regularity.Continuity.Representatives.ExistsContinuousForcedGlobalRepresentative.Proof

/-! Proof module for `PParabolic.exists_forced_waiting_representative`. -/

@[expose] public section

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

namespace PParabolic.Internal.TierB

private theorem b1_waiting_cylinder_ae {n : ℕ}
    {f g : PParabolic.Space n × ℝ → ℝ} (hfg : f =ᵐ[volume] g) (a b : ℝ) :
    f =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (Set.univ : Set (PParabolic.Space n)) a b] g := by
  change f =ᵐ[(volume.restrict (Set.univ : Set (PParabolic.Space n))).prod
    (volume.restrict (Set.Ioo a b))] g
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact ae_restrict_of_ae hfg

/-- Vanishing of the center at negative times reaches time zero by continuity. -/
private theorem b1_waiting_zero_time_by_continuity {n : ℕ}
    (V : PParabolic.Space n × ℝ → ℝ) (hV : Continuous V)
    (hzero : ∀ t : ℝ, t < 0 → V (0,t) = 0) : V (0,0) = 0 := by
  let g : ℝ → ℝ := fun t => V (0,t)
  have hg : Continuous g := hV.comp (continuous_const.prodMk continuous_id)
  have hclosed : IsClosed {t : ℝ | g t = 0} := isClosed_eq hg continuous_const
  have hsub : Iio (0 : ℝ) ⊆ {t : ℝ | g t = 0} := by
    intro t ht
    exact hzero t ht
  have hz : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by
    rw [closure_Iio (0 : ℝ)]
    exact (show (0 : ℝ) ≤ 0 from le_rfl)
  exact (hclosed.closure_subset_iff.mpr hsub) hz

/-- `exists_forced_waiting_representative` ((manuscript, `lem:forced-waiting`); ). Construct one
global continuous representative and retain it through the waiting estimate.
-/
theorem exists_forced_waiting_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ a b : ℝ, a < b →
        PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p univ a b U G) →
      (∀ a b : ℝ, a < b →
        PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p univ a b U f G) →
      MemLp f ⊤ (volume : Measure (PParabolic.Space n × ℝ)) →
      (∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        ∀ᵐ z ∂volume, z ∉ K → f z = 0) →
      (∀ᵐ z ∂volume, 0 ≤ f z) →
      (∃ M : ℝ, ∀ᵐ z ∂volume, 0 ≤ U z ∧ U z ≤ M) →
      (∀ R : ℝ, 0 < R → ∀ j : ℤ,
        (∫ z, f z ∂((volume.restrict (PParabolic.euclideanBall R)).prod
          (volume.restrict (Icc (-4*(2:ℝ)^(-(j:ℝ))) (-2*(2:ℝ)^(-(j:ℝ))))))) ≤
          ε*R^((n:ℝ)+p.val/(p.val-2))*((2:ℝ)^(-(j:ℝ)))^(-(1/(p.val-2)))) →
      (∃ τ : ℝ, U =ᵐ[volume.restrict (univ ×ˢ Iio τ)] (fun _ => 0)) →
      ∃ V : PParabolic.Space n × ℝ → ℝ,
        Continuous V ∧ V =ᵐ[volume] U ∧ (∀ z, 0 ≤ V z) ∧
        (∀ t : ℝ, t < 0 →
          let A := Set.range (fun r : {r : ℝ // 0 < r} =>
            r.val^(-((n:ℝ)+p.val/(p.val-2))) *
              ∫ x in PParabolic.euclideanBall r.val, V (x,t))
          BddAbove A ∧ sSup A ≤ C*ε*(-t)^(-(1/(p.val-2)))) ∧
        (∀ t : ℝ, t < 0 → V (0,t) = 0) ∧
        (∀ τ : ℝ, τ < 0 →
          f =ᵐ[volume.restrict (univ ×ˢ Ici τ)] (fun _ => 0) → V (0,0) = 0) := by
  obtain ⟨C, ε₀, hC, hε₀, hwaiting⟩ :=
    PParabolic.Boundary.Internal.Necessity.forced_waiting_source_lemma hn p hp
  refine ⟨C, ε₀, hC, hε₀, ?_⟩
  intro ε hε hεle U f G hlocal heq hf hcompact hf0 hbound hsource hpast
  rcases hcompact with ⟨K, hK, hsupport⟩
  rcases hbound with ⟨M₀, hM₀⟩
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hUabs : ∀ᵐ z ∂volume, |U z| ≤ M := by
    filter_upwards [hM₀] with z hz
    rw [abs_of_nonneg hz.1]
    exact hz.2.trans (le_max_left M₀ 0)
  have hflocal : ∀ a b : ℝ,
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (Set.univ : Set (PParabolic.Space n)) a b) := by
    intro a b
    have hmeasure :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (Set.univ : Set (PParabolic.Space n)) a b ≤ volume := by
      change (volume.restrict (Set.univ : Set (PParabolic.Space n))).prod
        (volume.restrict (Set.Ioo a b)) ≤ volume
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact Measure.restrict_le_self
    exact hf.mono_measure hmeasure
  obtain ⟨V, hVcont, hVU, hVabs⟩ :=
    PParabolic.Internal.TierB.exists_continuous_forced_global_representative
      hn p hp U f G hlocal heq hflocal M hM hUabs
  have hVUuniv : V =ᵐ[volume.restrict (Set.univ : Set (PParabolic.Space n × ℝ))] U := by
    simpa using hVU
  have hUinterval :
      ∀ᵐ z ∂volume.restrict (Set.univ : Set (PParabolic.Space n × ℝ)),
        0 ≤ U z ∧ U z ≤ M := by
    have hM₀univ :
        ∀ᵐ z ∂volume.restrict (Set.univ : Set (PParabolic.Space n × ℝ)),
          0 ≤ U z ∧ U z ≤ M₀ := by
      simpa using hM₀
    filter_upwards [hM₀univ] with z hz
    exact ⟨hz.1, hz.2.trans (le_max_left M₀ 0)⟩
  have hVbounds : ∀ z, 0 ≤ V z ∧ V z ≤ M := by
    intro z
    exact (_root_.PParabolic.Regularity.Internal.eqOn_overlap_and_bounds_of_continuous_representatives (n := n)).2.1
      Set.univ U V 0 M isOpen_univ hVcont.continuousOn hVUuniv hUinterval z (Set.mem_univ z)
  have hVnonneg : ∀ z, 0 ≤ V z := fun z => (hVbounds z).1
  have hVbounded : ∃ B : ℝ, ∀ z, |V z| ≤ B := by
    refine ⟨M, ?_⟩
    intro z
    exact abs_le.mpr ⟨neg_nonpos.mpr hM |>.trans (hVbounds z).1, (hVbounds z).2⟩
  obtain ⟨τ₀, hpastAE⟩ := hpast
  have hpastOpen :
      U =ᵐ[volume.restrict (Set.univ ∩ (Set.univ ×ˢ Iio τ₀))] (fun _ => (0 : ℝ)) := by
    simpa using hpastAE
  have hVpast := (_root_.PParabolic.Regularity.Internal.eqOn_overlap_and_bounds_of_continuous_representatives (n := n)).2.2
    Set.univ U V τ₀ isOpen_univ hVcont.continuousOn hVUuniv hpastOpen
  have hVzeroPast : ∃ τ : ℝ, ∀ x t, t < τ → V (x,t) = 0 := by
    refine ⟨τ₀, ?_⟩
    intro x t ht
    apply hVpast
    simp [ht]
  obtain ⟨fdagger, hdagger, hdaggerEq, hdaggerNonneg, _hsupportDag,
      _hdaggerGlobalMem, hdaggerLocalMem, _hdaggerLocalIff, hdaggerIntegrals,
      hdaggerDyadic⟩ :=
    _root_.PParabolic.Internal.TierB.ExistsForcedWaitingRepresentative.exists_essentially_bounded_source_representative_preserving_dyadic_integrals f hf K hK hsupport hf0
  have hdaggerCompact :
      ∃ H : Set (PParabolic.Space n × ℝ), IsCompact H ∧
        ∀ z, z ∉ H → fdagger z = 0 := by
    refine ⟨K, hK, ?_⟩
    intro z hz
    rw [hdagger]
    simp [hz]
  have hUV (a b : ℝ) (hab : a < b) :
      U =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (Set.univ : Set (PParabolic.Space n)) a b] V :=
    b1_waiting_cylinder_ae hVU.symm a b
  have hfg (a b : ℝ) (hab : a < b) :
      f =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (Set.univ : Set (PParabolic.Space n)) a b] fdagger :=
    b1_waiting_cylinder_ae hdaggerEq.symm a b
  have hlocalV : ∀ a b : ℝ, a < b →
      PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p univ a b V G := by
    intro a b hab
    exact (_root_.PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation.congr_ae_value_source_and_energy isOpen_univ hab
      (hlocal a b hab) (heq a b hab) (hUV a b hab) (hfg a b hab)).2
  have heqV : ∀ a b : ℝ, a < b →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation
        p univ a b V fdagger G := by
    intro a b hab
    exact (_root_.PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation.congr_ae_value_source_and_energy isOpen_univ hab
      (hlocal a b hab) (heq a b hab) (hUV a b hab) (hfg a b hab)).1
  have hsourceV : ∀ R : ℝ, 0 < R → ∀ j : ℤ,
      (∫ z, fdagger z ∂((volume.restrict (PParabolic.euclideanBall R)).prod
        (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime j)
          (-2 * PParabolic.Capacity.Necessity.dyadicTime j))))) ≤
        ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val *
          PParabolic.Capacity.Necessity.dyadicTime j ^
            (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := by
    intro R hR j
    calc
      (∫ z, fdagger z ∂((volume.restrict (PParabolic.euclideanBall R)).prod
        (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime j)
          (-2 * PParabolic.Capacity.Necessity.dyadicTime j))))) =
        ∫ z, f z ∂((volume.restrict (PParabolic.euclideanBall R)).prod
          (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime j)
            (-2 * PParabolic.Capacity.Necessity.dyadicTime j)))) := by
          exact hdaggerDyadic R hR j
      _ ≤ ε * R ^ ((n : ℝ) + p.val / (p.val - 2)) *
          ((2 : ℝ) ^ (-(j : ℝ))) ^ (-(1 / (p.val - 2))) := hsource R hR j
      _ = ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val *
          PParabolic.Capacity.Necessity.dyadicTime j ^
            (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := by
          rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm
            n p.val hp).1]
          unfold PParabolic.Capacity.Internal.Necessity.growthDelta
            PParabolic.Capacity.Necessity.dyadicTime
          rfl
  have hwaitingV := hwaiting ε hε.le hεle V fdagger G hlocalV heqV
    (fun a b => hdaggerLocalMem Set.univ a b) hdaggerCompact hdaggerNonneg
    hVcont hVbounded hVnonneg hsourceV hVzeroPast
  rcases hwaitingV with ⟨hgrowth, hVzeroNegative, _hending⟩
  have hgrowth' : ∀ t : ℝ, t < 0 →
      let A := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-((n : ℝ) + p.val / (p.val - 2))) *
          ∫ x in PParabolic.euclideanBall r.val, V (x,t))
      BddAbove A ∧ sSup A ≤ C * ε * (-t) ^ (-(1 / (p.val - 2))) := by
    intro t ht
    have hNu := (PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm
      n p.val hp).1
    simpa [hNu, PParabolic.Capacity.Internal.Necessity.growthDelta] using hgrowth t ht
  refine ⟨V, hVcont, hVU, hVnonneg, hgrowth', hVzeroNegative, ?_⟩
  intro τ _hτ hending
  exact b1_waiting_zero_time_by_continuity V hVcont hVzeroNegative

end PParabolic.Internal.TierB
