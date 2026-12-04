/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.NestedSpaceTimeBoxes
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.Supersolutions.Classes
import PParabolic.Obstacle.Penalty.ContinuousObstacleApproximation
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageContinuousOn.BarrierOscillation
import Mathlib.Tactic

/-! Contact-limit transfer for the balayage continuity proof. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Set Metric
open scoped Topology

namespace PParabolic.Internal.TierC.BalayageContinuousOn

private theorem obstacle_uniformContinuous_of_smooth_approximation
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function) (hψbound : ∀ z, ψ.function z ≤ a) :
    UniformContinuous ψ.function := by
  obtain ⟨ψseq, _N, _hNcompact, _hsupport, _hNΩ, hseq, herr⟩ :=
    PParabolic.GeneralReference.ObstacleDatum.exists_smooth_obstacle_approximation hn p (Or.inr hp) D b a ψ
      hψcont hψbound
  apply uniformContinuous_of_uniform_approx_of_uniformContinuous
  intro s hs
  obtain ⟨ε, hε, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hs
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / ε)
  have hmul : 2 < (j : ℝ) * ε := (div_lt_iff₀ hε).mp hj
  have hmul' : 2 < ((j : ℝ) + 1) * ε := by nlinarith
  have hden : 0 < (j : ℝ) + 1 := by positivity
  have herror : 2 / ((j : ℝ) + 1) < ε :=
    (div_lt_iff₀ hden).2 (by nlinarith)
  refine ⟨(ψseq j).function,
    (hseq j).1.continuous.uniformContinuous_of_tendsto_cocompact
      (hseq j).2.1.is_zero_at_infty, ?_⟩
  intro z
  apply hsub
  change dist (ψ.function z) ((ψseq j).function z) < ε
  rw [Real.dist_eq]
  calc
    |ψ.function z - (ψseq j).function z| =
        |(ψseq j).function z - ψ.function z| := abs_sub_comm _ _
    _ ≤ 2 / ((j : ℝ) + 1) := herr j z
    _ < ε := herror

/-- For the same literal balayage representative and obstacle, the actual vanishing
Poisson-barrier error and obstacle uniform continuity give the upper estimate at
every contact point. Lower semicontinuity of that same superparabolic
representative supplies the lower estimate, hence relative continuity on every
compact subset of the continuation. (manuscript, `lem:penalty`) -/
theorem degenerate_contact_uniform_transfer {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b a : ℝ)
    (ha : 0 ≤ a) (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (hψcont : Continuous ψ.function) (hψbound : ∀ z, ψ.function z ≤ a)
    (U : PParabolic.Analysis.Internal.Comparison.SpaceTime n → ℝ)
    (hUbal : ∀ z : PParabolic.GeneralReference.continuation D b,
      (U z.val : EReal) = PParabolic.GeneralReference.balayage p D b ψ z)
    (hUsuper : PParabolic.IsSuperparabolic p
      (PParabolic.GeneralReference.continuation D b)
      (fun z => (U z : EReal)))
    (hUbound : ∀ z ∈ PParabolic.GeneralReference.continuation D b,
      0 ≤ U z ∧ U z ≤ a)
    (K₀ : Set (PParabolic.Analysis.Internal.Comparison.SpaceTime n)) (hK₀ : IsCompact K₀)
    (hK₀Ω : K₀ ⊆ PParabolic.GeneralReference.continuation D b) :
    ∀ z ∈ K₀, U z = ψ.function z →
      ContinuousWithinAt U (PParabolic.GeneralReference.continuation D b) z := by
  have hψuniform := obstacle_uniformContinuous_of_smooth_approximation
    hn p hp D b a ψ hψcont hψbound
  obtain ⟨r₀, hr₀, ρ, β, hρlim, hβlim, hgeometry, hosc⟩ :=
    PParabolic.Internal.TierC.BalayageContinuousOn.degenerate_contact_barrier_oscillation hn p hp D b a ha ψ hψcont
      hψbound U hUbal hUsuper hUbound K₀ hK₀ hK₀Ω
  intro z hzK hcontact
  have hzΩ : z ∈ PParabolic.GeneralReference.continuation D b := hK₀Ω hzK
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δψ, hδψ, hψclose⟩ :=
    Metric.uniformContinuous_iff.mp hψuniform (ε / 8) (by positivity)
  have hρsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ρ r < δψ :=
    hρlim.eventually (Iio_mem_nhds hδψ)
  have hβsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), β r < ε / 4 :=
    hβlim.eventually (Iio_mem_nhds (by positivity))
  have hr₀small : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < r₀ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hr₀)
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := by
    simpa using (eventually_mem_nhdsWithin :
      ∀ᶠ r : ℝ in 𝓝[Ioi (0 : ℝ)] 0, r ∈ Ioi (0 : ℝ))
  obtain ⟨r, ⟨⟨hρr, hβr⟩, hr₀r⟩, hr⟩ :=
    (((hρsmall.and hβsmall).and hr₀small).and hrpos).exists
  have hscale := hgeometry r hr hr₀r
  have hsqrt : 0 < Real.sqrt ((n : ℝ) + 1) := by positivity
  let δu : ℝ := r / Real.sqrt ((n : ℝ) + 1)
  have hδu : 0 < δu := div_pos hr hsqrt
  obtain ⟨δl, hδl, hlow⟩ := Metric.mem_nhdsWithin_iff.mp <|
    (lowerSemicontinuousWithinAt_iff.mp (hUsuper.1 z hzΩ))
      ((U z - ε / 2 : ℝ) : EReal)
      (EReal.coe_lt_coe_iff.mpr (by linarith))
  refine ⟨min δl δu, lt_min hδl hδu, ?_⟩
  intro y hyΩ hydist
  have hydistL : dist y z < δl := lt_of_lt_of_le hydist (min_le_left _ _)
  have hydistU : dist y z < δu := lt_of_lt_of_le hydist (min_le_right _ _)
  have hlowE := hlow ⟨Metric.mem_ball.mpr hydistL, hyΩ⟩
  have hlowR : U z - ε / 2 < U y := EReal.coe_lt_coe_iff.mp hlowE
  have hdE : PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance y z < r := by
    have hcomparison := PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance_le_and_ge y z
    calc
      PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance y z ≤
          Real.sqrt ((n : ℝ) + 1) * dist y z := hcomparison.2
      _ < Real.sqrt ((n : ℝ) + 1) * δu :=
        mul_lt_mul_of_pos_left hydistU hsqrt
      _ = r := by
        dsimp [δu]
        field_simp
  have hupperBarrier := hosc r hr hr₀r z hzK hcontact y hdE
  let B := PParabolic.Analysis.Internal.Comparison.euclideanClosedSpaceTimeBall z (ρ r)
  have hBnonempty : B.Nonempty := by
    refine ⟨z, ?_⟩
    change PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance z z ≤ ρ r
    simpa [PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance] using (lt_trans hr hscale.1).le
  have hvals : (ψ.function '' B).Nonempty := hBnonempty.image ψ.function
  have hcloseOnBall : ∀ w ∈ B, |ψ.function w - ψ.function z| < ε / 8 := by
    intro w hw
    have hdistE : PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance w z ≤ ρ r := by
      calc
        PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance w z = PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance z w := by
          change dist (PParabolic.Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n w)
              (PParabolic.Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n z) = _
          exact dist_comm _ _
        _ ≤ ρ r := hw
    have hdistProd : dist w z < δψ := by
      calc
        dist w z ≤ PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance w z :=
          (PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance_le_and_ge w z).1
        _ ≤ ρ r := hdistE
        _ < δψ := hρr
    have hclose := hψclose hdistProd
    simpa only [Real.dist_eq] using hclose
  have hsup : sSup (ψ.function '' B) ≤ ψ.function z + ε / 8 := by
    apply csSup_le hvals
    rintro v ⟨w, hw, rfl⟩
    have h := (abs_lt.mp (hcloseOnBall w hw)).2
    linarith
  have hinf : ψ.function z - ε / 8 ≤ sInf (ψ.function '' B) := by
    apply le_csInf hvals
    rintro v ⟨w, hw, rfl⟩
    have h := (abs_lt.mp (hcloseOnBall w hw)).1
    linarith
  have hoscSmall :
      sSup (ψ.function '' B) - sInf (ψ.function '' B) ≤ ε / 4 := by
    dsimp [B]
    linarith
  have hupper : U y - U z < ε / 2 := by
    dsimp [B] at hoscSmall
    linarith [hupperBarrier, hβr]
  have habs : |U y - U z| < ε / 2 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [Real.dist_eq]
  exact habs.trans (by linarith)

end PParabolic.Internal.TierC.BalayageContinuousOn
