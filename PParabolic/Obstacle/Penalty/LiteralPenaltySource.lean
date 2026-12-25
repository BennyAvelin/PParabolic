/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Obstacle.Penalty.RadialCapClosure
public import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.Obstacle.Penalty.LiteralPenaltyTransfer
import PParabolic.Obstacle.Penalty.RadialBoundaryCapOverlap
import PParabolic.Obstacle.Penalty.SpatialTranslationRepresentatives
import PParabolic.Obstacle.Penalty.SmoothTranslations
import PParabolic.Elliptic.EllipticBoundaryCaps
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped ENNReal Topology
namespace Wiener.Evolution.Penalty
open Wiener.Comparison

private abbrev rcf_literal_penalty_nonneg_and_clipped {n : ℕ} :=
  @PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped n

private theorem boundary_cap_literal_raw_supersolution {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (_hbt : b < T) :
    PParabolic.IsWeakSupersolutionWith p
      (PParabolic.euclideanBall R ×ˢ Ioo b T)
      (fun z => PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap (n := n) p a r R z.1)
      (fun z => PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient (n := n) p a r R z.1) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b T
  let F : PParabolic.Space n → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R
  let G : PParabolic.Space n → PParabolic.HilbertVec n := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient p a r R
  let W : PParabolic.Space n → ℝ := fun x => -F x
  let G0 : PParabolic.Space n → PParabolic.HilbertVec n := fun x => -G x
  have hprops := PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties hn p a r R ha hr hrR
  rcases hprops with ⟨hFcont, _hfdiff, _hleft, _hright, _hderiv, _hderivBound,
    _hharm, _hannular, hgrad, hMF, hMG, hplateau, _hboundary, hrange,
    _hfluxAtR, _hfluxStrict, hfullFlux, hpositive⟩
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  have hMFq : MemLp F p.q (volume.restrict D) := by
    dsimp [F, D]
    exact hMF.mono_exponent le_top
  have hMGq : MemLp G p.q (volume.restrict D) := by
    dsimp [G, D]
    exact hMG.mono_exponent le_top
  have hWq : MemLp W p.q (volume.restrict D) := by
    change MemLp (-F) p.q (volume.restrict D)
    exact hMFq.neg
  have hG0q : MemLp G0 p.q (volume.restrict D) := by
    change MemLp (-G) p.q (volume.restrict D)
    exact hMGq.neg
  have hgrad0 : PParabolic.FunctionSpaces.HasWeakGradientOn D W (fun x i => G0 x i) := by
    change PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall R)
      (fun x => -PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap (n := n) p a r R x)
      (fun x i => -(PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient (n := n) p a r R x) i)
    simpa only [Pi.smul_apply, smul_eq_mul, neg_one_mul] using
      (PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) hgrad)
  have hRawEnergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U
      (fun z => F z.1) (fun z => G z.1) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [show U = D ×ˢ Ioo b T by rfl, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hMF.aestronglyMeasurable.comp_fst
    · rw [show U = D ×ˢ Ioo b T by rfl, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hMG.aestronglyMeasurable.comp_fst
    · intro V hV hcV s t hst hsub
      change closure V ×ˢ Icc s t ⊆ D ×ˢ Ioo b T at hsub
      have hVD : V ⊆ D := by
        intro x hx
        have hmid : (x, (s+t)/2) ∈ closure V ×ˢ Icc s t := by
          refine ⟨subset_closure hx, ?_⟩
          constructor <;> dsimp <;> linarith
        exact (hsub hmid).1
      let Wq : MemLp W p.q (volume.restrict V) :=
        hWq.mono_measure (Measure.restrict_mono hVD le_rfl)
      let G0q : MemLp G0 p.q (volume.restrict V) :=
        hG0q.mono_measure (Measure.restrict_mono hVD le_rfl)
      have hgradV : PParabolic.FunctionSpaces.HasWeakGradientOn V W (fun x i => G0 x i) :=
        PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hVD hgrad0
      have hVenergy := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p V hV
        (hcV.isBounded.subset subset_closure) W G0 Wq G0q hgradV 0 0 s t
      simpa [W, G0, F, G] using hVenergy
  let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) :=
    (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  have hBase := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval p D (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) W G0 hWq hG0q hgrad0 0 0 b T
  refine ⟨hRawEnergy, ?_⟩
  intro φ hφpos
  let φv : PParabolic.Space n × ℝ → ℝ := φ
  have htd := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative
    φ.property.1 φ.property.2.1 (ENNReal.ofReal p.conjugate)
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
  have htimeInt : Integrable
      (fun z => -(0-W z.1+0*z.2) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φv z)
      ((volume.restrict D).prod volume) := by
    apply PParabolic.Elliptic.Internal.Comparison.integrable_full_time_of_slab (volume.restrict D) b T _
      (hBase.value_memLp.neg.integrable_mul htd)
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ (fun h => hz (φ.property.2.2 h).2)
    change -(0-W z.1+0*z.2) * fderiv ℝ φv z (0,1) = 0
    rw [hd, zero_apply, mul_zero]
  have hfluxInt := PParabolic.Elliptic.Internal.Comparison.stationary_flux_pairing_integrable p D
    (PParabolic.Analysis.isBounded_euclideanBall R) G0 hG0q b T φv
    φ.property.1 φ.property.2.1 φ.property.2.2
  have htime := PParabolic.Elliptic.Internal.Comparison.affine_stationary_time_pairing p D (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) W G0 hWq hG0q hgrad0 0 0 b T φv
    φ.property.1 φ.property.2.1 φ.property.2.2
  have hellNeg : ∀ η : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ D → (∀ x, 0 ≤ η x) →
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G0 x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)))) ≤
          0 * ∫ x in D, η x := by
    intro η hη hcη hsη hηpos
    have hηflux := hpositive η hη hcη hsη hηpos
    have hηflux' : 0 ≤ (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)))) := by
      have heq : (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G x))
          (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)))) =
          (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient η x)) := by
        apply setIntegral_congr_ae
        · exact (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet
        · filter_upwards [] with x _
          rfl
      rw [heq]
      exact hηflux
    have heq : (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G0 x))
        (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)))) =
        -(∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G x))
          (PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ η x (PParabolic.FunctionSpaces.Internal.basisVec i)))) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with x
      simp [G0, PParabolic.Equation.Internal.Evolution.pFlux_neg, inner_neg_left]
    rw [heq]
    simpa only [zero_mul] using neg_nonpos.mpr hηflux'
  have hfluxBound := PParabolic.Elliptic.Internal.Comparison.stationary_joint_flux_bound p D
    (PParabolic.Analysis.isBounded_euclideanBall R) G0 hG0q 0 b T hellNeg φv
    φ.property.1 φ.property.2.1 φ.property.2.2 hφpos
  have hodd (v : PParabolic.HilbertVec n) : PParabolic.Equation.pFlux p (-v) = -PParabolic.Equation.pFlux p v := by
    simp only [PParabolic.Equation.pFlux, norm_neg, smul_neg]
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => F z.1)
      (fun z => G z.1) φv =
      (fun z => -(0-W z.1+0*z.2) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φv z -
        inner ℝ (PParabolic.Equation.pFlux p (G0 z.1))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φv z)) := by
    funext z
    simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, W, G0, G, hodd,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, sub_eq_add_neg]
  have hInt : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
      (fun z => F z.1) (fun z => G z.1) φv)
      ((volume.restrict D).prod volume) := by
    rw [heq]
    exact htimeInt.sub hfluxInt
  have hz : ∀ z : PParabolic.Space n × ℝ, z ∉ (Set.univ ×ˢ Ioo b T) →
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => F z.1) (fun z => G z.1)
        φv z = 0 := by
    intro z hz
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
    intro hts
    exact hz ⟨Set.mem_univ _, (φ.property.2.2 hts).2⟩
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hm : (((volume.restrict D).prod volume).restrict (Set.univ ×ˢ Ioo b T)) =
      (volume.restrict D).prod (volume.restrict (Ioo b T)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [← hm, setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  rw [heq, integral_sub htimeInt hfluxInt, htime]
  exact sub_nonneg.mpr (by simpa only [zero_mul] using hfluxBound)



private theorem literal_penalty_spatial_overlap_abs_le {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) u)
    (q : PParabolic.Space n) :
    let U := PParabolic.euclideanBall R ∩ ((fun x : PParabolic.Space n => x+q) ⁻¹' PParabolic.euclideanBall R)
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
      |u t (x+q)-u t x| ≤
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength q := by
  obtain ⟨_hnonneg, huClip⟩ := rcf_literal_penalty_nonneg_and_clipped hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
    b T hbt N ψ u hu
  exact PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_spatial_overlap_abs_le hn p a r R b T ha hr hrR hbt hp ψ hψ hcψ
    hsψ hψbounds N u huClip q

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.literal_smooth_penalty_spatial_translations {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) u) :
    0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ ∧
    0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R ∧
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∃ f : PParabolic.Space n → ℝ,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), f x = u t x) ∧
      (∀ x, R ≤ PParabolic.spatialLength x → f x = 0) ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ a) ∧
      (∀ x q : PParabolic.Space n, x ∈ PParabolic.euclideanBall R → x + q ∈ PParabolic.euclideanBall R →
        |f (x + q) - f x| ≤
          (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
            PParabolic.spatialLength q) ∧
      (∀ x y : PParabolic.Space n, |f x - f y| ≤
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength (x - y)) := by
  obtain ⟨_hnonneg, huClip⟩ := Wiener.Evolution.Penalty.rcf_literal_penalty_nonneg_and_clipped hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
    b T hbt N ψ u hu
  exact PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_penalty_spatial_translations hn p a r R b T ha hr hrR hbt hp ψ hψ
    hcψ hsψ hψbounds N hN u huClip

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.literal_smooth_penalty_time_translations {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) u) :
    0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ ∧
    (∃ δ : ℝ, 0 < δ ∧ b + 2 * δ < T ∧
      (∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc b (b + 2 * δ), ψ (x, t) = 0) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, t.val ≤ b + 2 * δ → u t = 0)) ∧
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      |u t x - u s x| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t.val - s.val| := by
  obtain ⟨_hnonneg, huClip⟩ := Wiener.Evolution.Penalty.rcf_literal_penalty_nonneg_and_clipped hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
    b T hbt N ψ u hu
  exact PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_penalty_time_translations hn p a r R b T ha hr hrR hbt hp ψ hψ
    hcψ hsψ hψbounds N hN u huClip

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.literal_smooth_penalty_joint_lipschitz_representative {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) u) :
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        U (x, t.val) = u t x) ∧
      (∀ t ∈ Icc b T, ∀ x, R ≤ PParabolic.spatialLength x → U (x, t) = 0) ∧
      (∀ x, U (x, b) = 0) ∧
      (∀ t ∈ Icc b T, ∀ x, 0 ≤ U (x, t) ∧ U (x, t) ≤ a) ∧
      (∀ t ∈ Icc b T, ∀ x q : PParabolic.Space n,
        x ∈ PParabolic.euclideanBall R → x + q ∈ PParabolic.euclideanBall R →
        |U (x + q, t) - U (x, t)| ≤
          (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
            PParabolic.spatialLength q) ∧
      (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x : PParabolic.Space n,
        |U (x, t) - U (x, s)| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t - s|) ∧
      (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
        |U (x, t) - U (y, s)| ≤
          (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
            PParabolic.spatialLength (x - y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t - s|) := by
  obtain ⟨_hnonneg, huClip⟩ := Wiener.Evolution.Penalty.rcf_literal_penalty_nonneg_and_clipped hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
    b T hbt N ψ u hu
  exact PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_penalty_joint_lipschitz_representative hn p a r R b T ha hr hrR hbt hp
    ψ hψ hcψ hsψ hψbounds N hN u huClip

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_le_boundary_cap {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) u) :
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      u t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x) ∧
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        U (x, t.val) = u t x) ∧
      ∀ z ∈ {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T,
        U z ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R z.1 := by
  obtain ⟨_hnonneg, huClip⟩ := Wiener.Evolution.Penalty.rcf_literal_penalty_nonneg_and_clipped hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
    b T hbt N ψ u hu
  exact PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_le_boundary_cap hn p a r R b T ha hr hrR hbt hp ψ hψ hcψ
    hsψ hψbounds N hN u huClip

private theorem literal_exists_radial_boundary_cap {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) :
    ∃ F : PParabolic.Space n → ℝ, ∃ G : PParabolic.Space n → PParabolic.HilbertVec n,
      (∃ f : ℝ → ℝ, F = fun x => f (PParabolic.spatialLength x)) ∧
      ContinuousOn F {x | PParabolic.spatialLength x ≤ R} ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall R) F (fun x i => G x i) ∧
      MemLp F ∞ (volume.restrict (PParabolic.euclideanBall R)) ∧
      MemLp G ∞ (volume.restrict (PParabolic.euclideanBall R)) ∧
      (∀ x ∈ PParabolic.euclideanBall r, F x = a) ∧
      (∀ x, PParabolic.spatialLength x = R → F x = 0) ∧
      (∀ x ∈ PParabolic.euclideanBall R, 0 ≤ F x ∧ F x ≤ a) ∧
      (∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ PParabolic.euclideanBall R → (∀ x, 0 ≤ φ x) →
        Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x))
          (volume.restrict (PParabolic.euclideanBall R)) ∧
        0 ≤ ∫ x in PParabolic.euclideanBall R, inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) ∧
      (∀ (b T : ℝ) (hbt : b < T)
        (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
        (ψ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T →
        (∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) →
        ∀ (N : ℕ), 1 ≤ N → ∀ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) u →
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), u t x ≤ F x) ∧
        ∃ U : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn U ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
            U (x, t.val) = u t x) ∧
          ∀ z ∈ {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T, U z ≤ F z.1) := by
  classical
  let F : PParabolic.Space n → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap (n := n) p a r R
  let G : PParabolic.Space n → PParabolic.HilbertVec n := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient (n := n) p a r R
  have hproperties := PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties hn p a r R ha hr hrR
  rcases hproperties with ⟨hFcont, _hFcd, _hfr, _hfR, _hderiv, _hderivBound,
    _hharm, _hannular, hweak, hMF, hMG, hplateau, hFboundary,
    hrange, _hflux, _hfluxstrict, hfull, hpositive⟩
  refine ⟨F, G, ?_, hFcont, hweak, hMF, hMG, ?_, hFboundary, ?_, ?_, ?_⟩
  · exact ⟨PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapProfile n p a r R, rfl⟩
  · intro x hx
    exact hplateau x hx.le
  · intro x hx
    exact hrange x hx.le
  · intro φ hφ hc hs hφ0
    have hfullφ := hfull φ hφ hc hs
    exact ⟨hfullφ.1, hpositive φ hφ hc hs hφ0⟩
  · intro b T hbt hp ψ hψ hcψ hsψ hψbounds N hN u hu
    obtain ⟨_hnonneg, huClip⟩ := rcf_literal_penalty_nonneg_and_clipped hn p
      (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
      b T hbt N ψ u hu
    exact PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_le_boundary_cap hn p a r R b T ha hr hrR hbt hp
      ψ hψ hcψ hsψ hψbounds N hN u hu

/-- Literal cap reaction, stationary supersolution, boundary/initial domination,
and comparison for the same supplied energy solution.
-/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_cap_reaction_and_comparison {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) u) :
    let F := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap (n := n) p a r R
    let G := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient (n := n) p a r R
    (∀ z ∈ {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T,
      ψ z ≤ F z.1 ∧ (N : ℝ) * max (ψ z - F z.1) 0 = 0) ∧
    PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo b T)
      (fun z => F z.1) (fun z => G z.1) ∧
    (∀ x, PParabolic.spatialLength x = R → F x = 0) ∧
    (∀ x, PParabolic.spatialLength x ≤ R → 0 ≤ F x) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      u t x ≤ F x) := by
  classical
  dsimp only
  let F : PParabolic.Space n → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap (n := n) p a r R
  let G : PParabolic.Space n → PParabolic.HilbertVec n := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient (n := n) p a r R
  have hprops := PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties hn p a r R ha hr hrR
  rcases hprops with ⟨_hFcont, _hfdiff, _hleft, _hright, _hderiv,
    _hderivBound, _hharm, _hannular, _hgrad, _hMF, _hMG, hplateau,
    hFboundary, hrange, _hfluxAtR, _hfluxStrict, _hfullFlux, _hpositive⟩
  obtain ⟨hcapAE, _U, _hUcont, _hUae, _hUorder⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_le_boundary_cap hn p a r R b T ha hr hrR hbt hp ψ hψ hcψ
      hsψ hψbounds N hN u hu
  have hRaw := Wiener.Evolution.Penalty.boundary_cap_literal_raw_supersolution hn p a r R b T ha hr hrR hbt
  refine ⟨?_, hRaw, hFboundary, ?_, hcapAE⟩
  · intro z hz
    rcases z with ⟨x,t⟩
    rcases hz with ⟨hxR, ht⟩
    have hψleF : ψ (x,t) ≤ F x := by
      by_cases hxr : PParabolic.spatialLength x ≤ r
      · change ψ (x,t) ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x
        rw [hplateau x hxr]
        exact (hψbounds (x,t)).2
      · have hψzero : ψ (x,t) = 0 := by
          apply Function.notMem_support.mp
          intro hmem
          have hts : (x,t) ∈ tsupport ψ := subset_tsupport ψ hmem
          have hrt : r < PParabolic.spatialLength x := lt_of_not_ge hxr
          exact (not_lt_of_ge hrt.le) (hsψ hts).1
        rw [hψzero]
        change 0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x
        exact (hrange x hxR).1
    exact ⟨hψleF, by
      rw [max_eq_right (sub_nonpos.mpr hψleF)]
      ring⟩
  · intro x hx
    exact (hrange x hx).1

private abbrev ZeroBoundarySliceEstimate {n : ℕ} (c : ℝ) : Prop :=
  ∀ (R L : ℝ), 0 < R → 0 ≤ L →
    ∀ f g : PParabolic.Space n → ℝ,
      (∀ x, R ≤ PParabolic.spatialLength x → f x = 0 ∧ g x = 0) →
      (∀ x y, |f x - f y| ≤ L * PParabolic.spatialLength (x - y)) →
      (∀ x y, |g x - g y| ≤ L * PParabolic.spatialLength (x - y)) →
      Integrable (fun x => |f x - g x| ^ 2) (volume.restrict (PParabolic.euclideanBall R)) ∧
      (L = 0 → f = 0 ∧ g = 0) ∧
      (0 < L → c * L ^ (-(n : ℝ)) *
        (sSup (Set.range (fun x => |f x - g x|))) ^ (n + 2) ≤
          ∫ x in PParabolic.euclideanBall R, |f x - g x| ^ 2)

private theorem literal_penalty_initially_obtained_body {n : ℕ} (hn : 2 ≤ n)
    (c : ℝ) (hslice : ZeroBoundarySliceEstimate (n := n) c)
    (p : PParabolic.Exponent) (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (hN : 1 ≤ N) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) u) :
    Continuous u ∧
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        U (x, t.val) = u t x) ∧
      (∀ t ∈ Icc b T, ∀ x, R ≤ PParabolic.spatialLength x → U (x, t) = 0) ∧
      (∀ x, U (x, b) = 0) ∧
      (∀ t ∈ Icc b T, ∀ x, 0 ≤ U (x, t) ∧ U (x, t) ≤ a) ∧
      (∀ t ∈ Icc b T, ∀ x q : PParabolic.Space n,
        x ∈ PParabolic.euclideanBall R → x + q ∈ PParabolic.euclideanBall R →
        |U (x + q, t) - U (x, t)| ≤
          (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
            PParabolic.spatialLength q) ∧
      (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x : PParabolic.Space n,
        |U (x, t) - U (x, s)| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t - s|) ∧
      (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
        |U (x, t) - U (y, s)| ≤
          (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
            PParabolic.spatialLength (x - y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t - s|) ∧
      (let L := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R
       0 ≤ L ∧
       (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
         Integrable (fun x => |U (x, t.val) - U (x, s.val)| ^ 2)
           (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ∧
         (L = 0 → (fun x => U (x, t.val)) = 0 ∧ (fun x => U (x, s.val)) = 0) ∧
         (0 < L → c * L ^ (-(n : ℝ)) *
           (sSup (Set.range (fun x => |U (x, t.val) - U (x, s.val)|))) ^ (n + 2) ≤
             ‖u t - u s‖ ^ 2)) ∧
       (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖u t - u s‖ ^ 2 =
         ∫ x in PParabolic.euclideanBall R, |U (x, t.val) - U (x, s.val)| ^ 2) ∧
       (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
         Tendsto (fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T =>
           sSup (Set.range (fun x => |U (x, s.val) - U (x, t.val)|)))
           (𝓝 t) (𝓝 0))) := by
  have hspatial := @PParabolic.Obstacle.Internal.Evolution.Penalty.literal_smooth_penalty_spatial_translations n hn p a r R b T
    ha hr hrR hbt hp ψ hψ hcψ hsψ hψbounds N hN u hu
  rcases hspatial with ⟨hLψ, hLF, _hspatial⟩
  have htime := @PParabolic.Obstacle.Internal.Evolution.Penalty.literal_smooth_penalty_time_translations n hn p a r R b T
    ha hr hrR hbt hp ψ hψ hcψ hsψ hψbounds N hN u hu
  rcases htime with ⟨_hM, _hinitialStrip, _htimeAE⟩
  obtain ⟨U, hUcont, hUae, hUzero, hUb, hUrange, hUspatial, hUtime, hUjoint⟩ :=
    @PParabolic.Obstacle.Internal.Evolution.Penalty.literal_smooth_penalty_joint_lipschitz_representative n hn p a r R b T
      ha hr hrR hbt hp ψ hψ hcψ hsψ hψbounds N hN u hu
  have hL : 0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R :=
    add_nonneg hLψ hLF
  have hnormEq (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      ‖u t-u s‖ ^ 2 = ∫ x in PParabolic.euclideanBall R,
        |U (x, t.val) - U (x, s.val)| ^ 2 := by
    have haeSub : (fun x => U (x, t.val) - U (x, s.val)) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (fun x => (u t-u s) x) := by
      filter_upwards [hUae t, hUae s, Lp.coeFn_sub (u t) (u s)] with x ht hs hsub
      calc
        U (x, t.val) - U (x, s.val) = (u t) x - (u s) x := by rw [ht, hs]
        _ = (u t-u s) x := hsub.symm
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [haeSub] with x hx
    rw [← hx]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs]
  refine ⟨u.continuous, U, hUcont, hUae, hUzero, hUb, hUrange,
    hUspatial, hUtime, hUjoint, hL, ?_, ?_, ?_⟩
  · intro s t
    let L := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R
    let f : PParabolic.Space n → ℝ := fun x => U (x, t.val)
    let g : PParabolic.Space n → ℝ := fun x => U (x, s.val)
    have hzero : ∀ x, R ≤ PParabolic.spatialLength x → f x = 0 ∧ g x = 0 := by
      intro x hx
      exact ⟨hUzero t.val t.property x hx, hUzero s.val s.property x hx⟩
    have hLip (τ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x y : PParabolic.Space n) :
        |U (x, τ.val) - U (y, τ.val)| ≤ L * PParabolic.spatialLength (x-y) := by
      have h := hUjoint τ.val τ.property τ.val τ.property x y
      simpa [L] using h
    have hfg : ∀ x y, |f x-f y| ≤ L * PParabolic.spatialLength (x-y) := by
      intro x y
      exact hLip t x y
    have hgg : ∀ x y, |g x-g y| ≤ L * PParabolic.spatialLength (x-y) := by
      intro x y
      exact hLip s x y
    have hsliceST := hslice R L (lt_trans hr hrR) hL f g hzero hfg hgg
    refine ⟨?_, ?_, ?_⟩
    · exact hsliceST.1
    · intro hLzero
      exact hsliceST.2.1 hLzero
    · intro hLpos
      calc
        c * L ^ (-(n : ℝ)) *
            (sSup (Set.range (fun x => |f x-g x|))) ^ (n + 2) ≤
            ∫ x in PParabolic.euclideanBall R, |f x-g x| ^ 2 := hsliceST.2.2 hLpos
        _ = ‖u t-u s‖ ^ 2 := by
          simpa [f, g] using (hnormEq s t).symm
  · intro s t
    exact hnormEq s t
  · intro t
    let S := fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T =>
      Set.range (fun x => |U (x, s.val) - U (x, t.val)|)
    have hpoint (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x : PParabolic.Space n) :
        |U (x, s.val) - U (x, t.val)| ≤
          PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |s.val-t.val| := by
      have h := hUtime s.val s.property t.val t.property x
      simpa only [abs_sub_comm] using h
    have hupper (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : sSup (S s) ≤
        PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |s.val-t.val| := by
      apply csSup_le (Set.range_nonempty _)
      rintro y ⟨x, rfl⟩
      exact hpoint s x
    have hlower (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : 0 ≤ sSup (S s) := by
      have hbdd : BddAbove (S s) := ⟨PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |s.val-t.val|,
        by rintro y ⟨x, rfl⟩; exact hpoint s x⟩
      exact (abs_nonneg _).trans (le_csSup hbdd (Set.mem_range_self (0 : PParabolic.Space n)))
    have hupperTendsto : Tendsto
        (fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |s.val-t.val|)
        (𝓝 t) (𝓝 0) := by
      have hcont : Continuous (fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T =>
          PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |s.val-t.val|) :=
        continuous_const.mul (continuous_abs.comp
          (continuous_subtype_val.sub continuous_const))
      simpa using hcont.tendsto t
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupperTendsto
      (fun s => hlower s) (fun s => hupper s)

/-- The initial comparison estimate, with its quantitative bound
on the ACTUAL slices of one common representative. c depends only on n.
-/
private theorem literal_penalty_initially_obtained {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : PParabolic.Exponent)
    (a r R b T : ℝ) (_ha : 0 ≤ a) (_hr : 0 < r) (_hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
    HasCompactSupport ψ → tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T →
    (∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) →
    ∀ (N : ℕ), 1 ≤ N → ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => (N : ℝ) * max (ψ (x, t.val) - s) 0) u →
    Continuous u ∧
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        U (x, t.val) = u t x) ∧
      (∀ t ∈ Icc b T, ∀ x, R ≤ PParabolic.spatialLength x → U (x, t) = 0) ∧
      (∀ x, U (x, b) = 0) ∧
      (∀ t ∈ Icc b T, ∀ x, 0 ≤ U (x, t) ∧ U (x, t) ≤ a) ∧
      (∀ t ∈ Icc b T, ∀ x q : PParabolic.Space n,
        x ∈ PParabolic.euclideanBall R → x + q ∈ PParabolic.euclideanBall R →
        |U (x + q, t) - U (x, t)| ≤
          (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
            PParabolic.spatialLength q) ∧
      (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x : PParabolic.Space n,
        |U (x, t) - U (x, s)| ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t - s|) ∧
      (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
        |U (x, t) - U (y, s)| ≤
          (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
            PParabolic.spatialLength (x - y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t - s|) ∧
      (let L := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R
       0 ≤ L ∧
       (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
         Integrable (fun x => |U (x, t.val) - U (x, s.val)| ^ 2)
           (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ∧
         (L = 0 → (fun x => U (x, t.val)) = 0 ∧ (fun x => U (x, s.val)) = 0) ∧
         (0 < L → c * L ^ (-(n : ℝ)) *
           (sSup (Set.range (fun x => |U (x, t.val) - U (x, s.val)|))) ^ (n + 2) ≤
             ‖u t - u s‖ ^ 2)) ∧
       (∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ‖u t - u s‖ ^ 2 =
         ∫ x in PParabolic.euclideanBall R, |U (x, t.val) - U (x, s.val)| ^ 2) ∧
       (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
         Tendsto (fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T =>
           sSup (Set.range (fun x => |U (x, s.val) - U (x, t.val)|)))
           (𝓝 t) (𝓝 0))) := by
  obtain ⟨c, hcpos, hslice⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.zero_boundary_lipschitz_slice_estimate hn
  refine ⟨c, hcpos, ?_⟩
  intro p a r R b T ha hr hrR hbt hp ψ hψ hcψ hsψ hψbounds N hN u hu
  have ha_use : 0 ≤ a := ha
  have hr_use : 0 < r := hr
  have hrR_use : r < R := hrR
  exact literal_penalty_initially_obtained_body hn c hslice p a r R b T
    ha_use hr_use hrR_use hbt hp ψ hψ hcψ hsψ hψbounds N hN u hu

end Wiener.Evolution.Penalty
end
