/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Limits.FiniteMaxPotentialConvergence
public import PParabolic.Capacity.Infrastructure.Necessity.RestrictedDensityHeightCapacity
import PParabolic.Obstacle.Penalty.Necessity.PenaltyActualForcingEnergy
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty
open Wiener.Replacement Wiener.LocalEnergy.Weak Wiener.Capacity
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem compact_data_same_fields {n : ℕ} (d : PParabolic.CapacityDatum n)
    (a : ℝ) (K : Set (PParabolic.Space n × ℝ)) (hr : 0 < d.radius)
    (hbc : d.bottom < d.top) (ha : 0 < a) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d.radius) d.bottom d.top)
    (hh : d.height = a) (hs : d.compactSet = K) :
    (⟨d.radius,d.bottom,d.top,a,K,hr,hbc,ha,hK,hKQ⟩ : PParabolic.CapacityDatum n) = d := by
  cases d with
  | mk radius bottom top height compactSet radius_pos bottom_lt_top height_pos isCompact subset =>
    dsimp at hh hs ⊢
    subst height
    subst compactSet
    rfl

/-- The compact-capacity use for the literal finite-maximum penalties. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_local_budget_source_restriction_use_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (I : Finset ℕ) (hI : I.Nonempty) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (O L : ℕ → Set (PParabolic.Space n × ℝ))
    (hψdata : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧
      HasCompactSupport (ψi i) ∧ tsupport (ψi i) ⊆ O i ∪ L i ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ a)
    (href : ∀ i ∈ I, O i ∪ L i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (D : ℕ → PParabolic.CapacityDatum n)
    (hDset : ∀ i ∈ I, (D i).compactSet = O i)
    (hDheight : ∀ i ∈ I, (D i).height = a)
    (hDspace : ∀ i ∈ I, closure (PParabolic.euclideanBall (n := n) (D i).radius) ⊆ PParabolic.euclideanBall R)
    (hDbottom : ∀ i ∈ I, b < (D i).bottom)
    (hDtop : ∀ i ∈ I, (D i).top < c+1)
 :
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    let ψ := I.sup' hI ψi
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
        hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
      (∀ j z, z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (paths j T hT).interior t) ∧
      ∀ i ∈ I, ∀ j,
        (∫ y in O i, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0 ∂volume) ≤
          (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding (D i)).toReal := by
  classical
  let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
  let ψ := I.sup' hI ψi
  have hbt : b < c+1 := by linarith
  obtain ⟨hψ, _hcψ, _hsψ, hψbounds, hpE, paths, u, _f, _U, _G, _H, _μ, _ν,
    _B, _C, hwhole, _hpot⟩ :=
    PParabolic.Capacity.Internal.Necessity.necessity_finite_max_potentials_use_source hn p hpStanding R hR b c a hbc ha.le
      I hI ψi O L hψdata href
  obtain ⟨hsol, _huniq, hucont, hsections, hubounds, _hrest⟩ := hwhole
  refine ⟨paths,u, ?_, hucont, hubounds, ?_, ?_⟩
  · intro j T hT
    exact hsol j T hT
  · intro j T hT
    exact (hsections j T hT).2
  · intro i hi j
    let Di := D i
    have hO : O i ⊆ PParabolic.euclideanBall R ×ˢ Ioo b (c+1) := by
      intro y hy
      have hz := (href i hi) (Or.inl hy)
      exact ⟨hz.1, hz.2.1, hz.2.2.trans (by linarith)⟩
    obtain ⟨f,z,d,hfm,hf,hP,he,hbound,hfEq⟩ :=
      PParabolic.Obstacle.Internal.Necessity.penalty_actual_forcing_energy_witness hn p
        (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) R b (c+1) a hbt
        ψ hψ hψbounds j (u j) (paths j (c+1) hbt) (hsol j (c+1) hbt)
        (hucont j) (hubounds j) (hsections j (c+1) hbt).2
    have hR' : 0 < Di.radius := Di.radius_pos
    have hK : IsCompact (O i) := by rw [← hDset i hi]; exact Di.isCompact
    have hKQ : O i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall Di.radius) Di.bottom Di.top := by
      rw [← hDset i hi]
      exact Di.subset
    have hM : 0 ≤ ((j+1:ℕ):ℝ)*a := mul_nonneg (Nat.cast_nonneg _) ha.le
    have huse := PParabolic.Capacity.Internal.Necessity.restricted_density_height_capacity_use_source hn p hpStanding
      R Di.radius b Di.bottom Di.top (c+1) (((j+1:ℕ):ℝ)*a) a hR'
      (hDspace i hi) (hDbottom i hi) Di.bottom_lt_top (hDtop i hi) hM ha
      (O i) hK hKQ f hfm hf (paths j (c+1) hbt) z d hP he hbound
    have hEq : (⟨Di.radius,Di.bottom,Di.top,a,O i,hR',Di.bottom_lt_top,ha,hK,hKQ⟩ : PParabolic.CapacityDatum n) = Di :=
      Wiener.Necessity.compact_data_same_fields Di a (O i) hR' Di.bottom_lt_top ha hK hKQ (hDheight i hi) (hDset i hi)
    have hInt : (∫ y in O i, f y ∂volume) =
        ∫ y in O i, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0 ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with y hy
      exact hfEq y (hO hy)
    rw [hEq] at huse
    simpa only [hInt] using huse.2.2.2.2.2.2

end Wiener.Necessity
end
