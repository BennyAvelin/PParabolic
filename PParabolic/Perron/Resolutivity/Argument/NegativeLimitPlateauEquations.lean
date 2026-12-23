/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Uses the source-limit definitions from
`PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits`. -/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import PParabolic.Obstacle.Resolutivity.Argument.NegativeObstacleApproximationIdentification
import PParabolic.Perron.Resolutivity.Argument.FSourceTestIntegrability
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.ShiftedMinty
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology

private theorem positive_source_plateau_tail {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (ns : ℕ → ℕ) 
    (_h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) :
    ∀ K, IsCompact K → K ⊆ Θ → ∃ N, ∀ᶠ z in 𝓝ˢ K,
      ∀ m, N ≤ m → c.ρ (ns m) z = 1 := by
  have hcut := hc.2.2.2.2.1
  have hplateau := hcut.2.2.2.2.2.2.1
  have hindex (m : ℕ) : m ≤ ns m := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m hm => exact Nat.succ_le_of_lt (hm.trans_lt (h6d.1 (Nat.lt_succ_self m)))
  intro K hK hKΘ
  obtain ⟨N,hN⟩ := hplateau K hK hKΘ
  refine ⟨N,?_⟩
  filter_upwards [hN] with z hz
  intro m hm
  exact hz (ns m) (hm.trans (hindex m))

private theorem negative_plateau_collar {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ)
     (h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H) :
    ∀ K, IsCompact K → K ⊆ Θ → ∃ N : ℕ, ∃ O : Set (PParabolic.Space n × ℝ),
      IsOpen O ∧ K ⊆ O ∧ O ⊆ Θ ∧
      ∀ m, N ≤ m → ∀ z ∈ O, c.ρ (ns m) z = 1 ∧ (c.ψ (ns m)).val z = -c.M := by
  intro K hK hKΘ
  obtain ⟨N, hN⟩ := positive_source_plateau_tail d Θ D c W H ns h6a h6d hc K hK hKΘ
  obtain ⟨V, hV, hKV, hVeq⟩ := mem_nhdsSet_iff_exists.mp hN
  refine ⟨N, V ∩ Θ, hV.inter hΘ, fun z hz => ⟨hKV hz, hKΘ hz⟩,
    inter_subset_right, ?_⟩
  intro m hm z hz
  have hr := hVeq hz.1 m hm
  refine ⟨hr, ?_⟩
  rw [hc.2.2.2.2.2 (ns m) z, hr, mul_one]

private theorem sourceDistribution_adapter {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) (φ : PParabolic.Space n × ℝ → ℝ) :
    let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ
    let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d'
    let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
    let phys := F.limit g data a
    (fun z => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a phys φ z) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) φ := by
  dsimp only
  let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ
  let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d'
  let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
  let phys := F.limit g data a
  have hf := PParabolic.Existence.Internal.Replacement.coeFn_shiftedFluxLp p a (phys.G phys.u)
  filter_upwards [hf] with z hz
  exact congrArg (fun ξ : PParabolic.HilbertVec n =>
    -F.valueMap g phys.u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z +
      inner ℝ ξ (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) - data.q z * φ z) hz

private theorem c29_source_plateau {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (Θ O : Set (PParabolic.Space n × ℝ))
    (hΘQ : Θ ⊆ d.Q) (hO : IsOpen O) (hOΘ : O ⊆ Θ)
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (hequations : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalEquations p n F)
    (q : PParabolic.Perron.Internal.Resolutivity.Argument.SourceForce d) (ψ : PParabolic.Perron.Internal.Resolutivity.Argument.SourceObstacle d)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (M : ℝ) (hM : d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm q < M)
    (hψ : ∀ z ∈ O, ψ.val z = -M)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ O) :
    Integrable (PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) φ)
      (volume.restrict Θ) ∧
    (∫ z in Θ, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a (PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a) φ z) = 0 := by
  let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d q ψ
  let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d'
  let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
  let phys := F.limit g data a
  let u := PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F q ψ a
  have hOQ : O ⊆ g.Q := hOΘ.trans hΘQ
  have hm : g.T * ‖data.q‖ < M := hM
  have heq := (hequations g data a).2 O hO hOQ M hm hψ φ hφ hcφ hsφ
  have hae := sourceDistribution_adapter d F q ψ a φ
  have hsource : (∫ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ z ∂
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict O) = 0 := by
    calc
      _ = ∫ z, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a phys φ z ∂g.μ.restrict O := by
        apply integral_congr_ae
        exact ae_mono Measure.restrict_le_self hae.symm
      _ = 0 := heq
  have hμO : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).restrict O = volume.restrict O := by
    calc
      _ = (volume.restrict d.Q).restrict O :=
        congrArg (fun μ : Measure (PParabolic.Space n × ℝ) => μ.restrict O)
          (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d).symm
      _ = volume.restrict O := by
        rw [Measure.restrict_restrict hO.measurableSet,
          inter_eq_left.mpr (hOΘ.trans hΘQ)]
  have hint := (PParabolic.Perron.Internal.Resolutivity.Argument.source_test_integrability d q a u φ hφ hcφ).2.2
  have hμΘ : volume.restrict Θ ≤ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d :=
    (Measure.restrict_mono hΘQ le_rfl).trans (PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d).le
  refine ⟨hint.mono_measure hμΘ, ?_⟩
  calc
    _ = ∫ z, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand_zero_off_support q a u φ (fun hh => hz (hOΘ (hsφ hh)))
    _ = ∫ z in O, PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand q a u φ z := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact PParabolic.Perron.Internal.Resolutivity.Argument.sourceEquationIntegrand_zero_off_support q a u φ (fun hh => hz (hsφ hh))
    _ = 0 := by rw [← hμO]; exact hsource

/-- The equation and stability estimates apply to both negative corrections on
the same source plateau tail, retaining the strict bound and plateau collar. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_c13_plateau_equations {n : ℕ} (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (hΘQ : closure Θ ⊆ d.Q) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (hC29 :
      (∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalEquations p n F) ∧
      (p.val ≤ 2 → ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B : ℝ), 0 ≤ K → 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalSingularEstimate p g K B C F) ∧
      (2 < p.val → ∃ Cst : ℝ, 0 < Cst ∧
        ∀ (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n),
          PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalDegenerateEstimate p n Cst F))
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) 
    (h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H) :
    d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q < c.M ∧
    (∀ K, IsCompact K → K ⊆ Θ → ∃ N : ℕ, ∃ O : Set (PParabolic.Space n × ℝ),
      IsOpen O ∧ K ⊆ O ∧ O ⊆ Θ ∧ ∀ m, N ≤ m → ∀ z ∈ O,
        c.ρ (ns m) z = 1 ∧ (c.ψ (ns m)).val z = -c.M) ∧
    PParabolic.Perron.Internal.Resolutivity.Argument.negativeFinitePlateauBody d Θ D c W H ns := by
  have hm := hc.2.2.2.1
  have hle : d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q ≤ d.T * max c.h (PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) d.T_pos.le
  have hM : d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q < c.M := by linarith
  have hcollar := Wiener.Resolutivity.Argument.negative_plateau_collar d Θ hΘ D c hc W H ns h6a h6d
  have hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R :=
    PParabolic.Obstacle.Internal.Resolutivity.Argument.negative_c30_c26_identification p Cen Cst F R h30
  have hequations : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C29PhysicalEquations p n F := hC29.1 F R hident
  refine ⟨hM, hcollar, ?_⟩
  intro K hK hKΘ
  obtain ⟨N, O, hO, hKO, hOΘ, htail⟩ := hcollar K hK hKΘ
  refine ⟨N, ?_⟩
  intro m hm j φ hsφ
  have hψ : ∀ z ∈ O, (c.ψ (ns m)).val z = -c.M := fun z hz => (htail m hm z hz).2
  have hs : tsupport φ.val ⊆ O := hsφ.trans hKO
  have hOne := Wiener.Resolutivity.Argument.c29_source_plateau d Θ O (subset_closure.trans hΘQ) hO hOΘ F hequations
    c.q (c.ψ (ns m)) (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) c.M hM hψ
    φ.val φ.property.1 φ.property.2.1 hs
  have hTwo := Wiener.Resolutivity.Argument.c29_source_plateau d Θ O (subset_closure.trans hΘQ) hO hOΘ F hequations
    c.q (c.ψ (ns m)) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) c.M hM hψ
    φ.val φ.property.1 φ.property.2.1 hs
  have hpairOne : (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 =
      PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.q (c.ψ (ns m)) (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) := by
    change W c.q (c.ψ (ns m)) (PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j) = _
    rw [hW]
  have hpairTwo : (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2 =
      PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F c.q (c.ψ (ns m)) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) := by
    change W c.q (c.ψ (ns m)) (PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H) = _
    rw [hW]
  exact ⟨hpairOne ▸ hOne.1, hpairTwo ▸ hTwo.1,
    hpairOne ▸ hOne.2, hpairTwo ▸ hTwo.2⟩
end Wiener.Resolutivity.Argument
end
