/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Obstacle.Shifted.ObstacleExistenceAndStability

/-! Shifted-obstacle carriers and expanded certificates. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology NNReal BigOperators

namespace PParabolic

-- Reuse the instances in the existing source interface without adding declarations.
attribute [local instance]
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.backgroundLimitXModule
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.backgroundLimitGraphGroup
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.backgroundLimitGraphSpace
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.backgroundLimitGraphComplete

/-- The spatial geometry and time interval of a shifted-obstacle problem. -/
abbrev ShiftedObstacleGeometry (n : ℕ) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n

/-- The source and obstacle data on a shifted-obstacle geometry. -/
abbrev ShiftedObstacleDatum {n : ℕ} (g : ShiftedObstacleGeometry n) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g

/-- A physical shifted-obstacle state with its path and gradient map. -/
abbrev ShiftedObstacleState {n : ℕ} (p : PParabolic.Exponent) (g : ShiftedObstacleGeometry n) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceLimit p g

/-- A family of physical shifted-obstacle states for all admissible data. -/
abbrev ShiftedObstacleFamily (p : PParabolic.Exponent) (n : ℕ) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n

/-- A family of regularized shifted-obstacle solutions. -/
abbrev ShiftedObstacleRegularizedFamily (p : PParabolic.Exponent) (n : ℕ) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n

/-- Physical coherence, approximation, bounds, equations, monotonicity, and stability for one family. -/
structure ShiftedObstaclePhysicalCertificate (p : PParabolic.Exponent) (n : ℕ) (Cen Cst : ℝ) (F : ShiftedObstacleFamily p n) : Prop where
  /-- The gradient map has the required sections. -/
  gradient_sections :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGradientSections p g w.G
  /-- The path agrees with the physical state. -/
  path_agreement :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourcePathAgreement p g w.u w.U
  /-- The path starts from zero. -/
  initial_zero :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    w.U (PParabolic.FunctionSpaces.Evolution.initialTime g.T_pos) = 0
  /-- Smooth coefficient approximations converge in path and gradient. -/
  smooth_approximation :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    (∀ seq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a,
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
            ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
              ‖(F.limit g data (seq.fields k).coefficient).U t - w.U t‖ < ε) ∧
          Tendsto (fun k =>
            (F.limit g data (seq.fields k).coefficient).G
              (F.limit g data (seq.fields k).coefficient).u) atTop (𝓝 (w.G w.u)))
  /-- The solution lies between the obstacle, zero, and the source lower bound. -/
  pointwise_bounds :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    (∀ᵐ y ∂g.μ, data.psi y ≤ F.valueMap g w.u y ∧ F.valueMap g w.u y ≤ 0 ∧
          -(y.2 * ‖data.q‖) ≤ F.valueMap g w.u y)
  /-- The physical energy obeys the uniform bound. -/
  energy_bound :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    ((⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
          Cen * (‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal))
  /-- The degenerate energy bound is independent of the background coefficient. -/
  degenerate_energy_bound :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    (2 < p.val → (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖w.U t‖ ^ (2 : ℕ)) + ‖w.G w.u‖ ^ p.val ≤
          Cen * (g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal))
  /-- The distribution is nonnegative on nonnegative tests. -/
  distribution_sign :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    (∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ g.Q → (∀ y, 0 ≤ φ y) →
          0 ≤ ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ y ∂g.μ)
  /-- The equation holds on the stated inactive region. -/
  inactive_region_equation :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g) (a : Lp (PParabolic.HilbertVec n) p.q g.μ),
        let w := F.limit g data a
    (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → O ⊆ g.Q →
          ∀ M : ℝ, g.T * ‖data.q‖ < M → (∀ y ∈ O, data.psi y = -M) →
          ∀ φ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ O →
          (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a w φ y ∂g.μ.restrict O) = 0)
  /-- Ordered obstacles with a common source give ordered solutions. -/
  monotonicity :
    ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data₁ data₂ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g), data₁.q = data₂.q →
        (∀ y ∈ g.Q, data₁.psi y ≤ data₂.psi y) →
        ∀ a : Lp (PParabolic.HilbertVec n) p.q g.μ, ∀ᵐ y ∂g.μ,
          F.valueMap g (F.limit g data₁ a).u y ≤ F.valueMap g (F.limit g data₂ a).u y
  /-- Singular stability holds uniformly on the stated bounded sets. -/
  singular_stability :
    p.val ≤ 2 → ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (K B : ℝ), 0 ≤ K → 0 ≤ B →
        ∃ C : ℝ, 0 < C ∧ ∀ (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g), ‖data.q‖ ≤ K →
          ∀ a b : Lp (PParabolic.HilbertVec n) p.q g.μ, ‖a‖ + ‖b‖ ≤ B →
          (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
            ‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
          ‖(F.limit g data a).G (F.limit g data a).u -
            (F.limit g data b).G (F.limit g data b).u‖ ^ (2 : ℕ) ≤
          C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u) -
            PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)‖ ^ (2 : ℕ)
  /-- The degenerate stability estimate uses the common constant. -/
  degenerate_stability :
    2 < p.val → ∀ (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
        (a b : Lp (PParabolic.HilbertVec n) p.q g.μ),
        (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
          ‖(F.limit g data a).U t - (F.limit g data b).U t‖ ^ (2 : ℕ)) +
        ‖(F.limit g data a).G (F.limit g data a).u -
          (F.limit g data b).G (F.limit g data b).u‖ ^ p.val ≤
        Cst * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data b).G (F.limit g data b).u) -
          PParabolic.Obstacle.Internal.shiftedFluxLp p b ((F.limit g data b).G (F.limit g data b).u)‖ ^ p.dual.val

/-- Expand the existing physical claims into their twelve named fields. -/
def ShiftedObstaclePhysicalCertificate.ofLegacy {p : PParabolic.Exponent} {n : ℕ} {Cen Cst : ℝ} {F : ShiftedObstacleFamily p n}
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F) : ShiftedObstaclePhysicalCertificate p n Cen Cst F where
  gradient_sections := by intro g data a; exact (h.1 g data a).1
  path_agreement := by intro g data a; exact (h.1 g data a).2.1
  initial_zero := by intro g data a; exact (h.1 g data a).2.2.1
  smooth_approximation := by intro g data a; exact (h.1 g data a).2.2.2.1
  pointwise_bounds := by intro g data a; exact (h.1 g data a).2.2.2.2.1
  energy_bound := by intro g data a; exact (h.1 g data a).2.2.2.2.2.1
  degenerate_energy_bound := by intro g data a; exact (h.1 g data a).2.2.2.2.2.2.1
  distribution_sign := by intro g data a; exact (h.1 g data a).2.2.2.2.2.2.2.1
  inactive_region_equation := by intro g data a; exact (h.1 g data a).2.2.2.2.2.2.2.2
  monotonicity := h.2.1
  singular_stability := h.2.2.1
  degenerate_stability := h.2.2.2

/-- Recover the existing physical claims on the same family and constants. -/
theorem ShiftedObstaclePhysicalCertificate.toLegacy {p : PParabolic.Exponent} {n : ℕ} {Cen Cst : ℝ} {F : ShiftedObstacleFamily p n}
    (c : ShiftedObstaclePhysicalCertificate p n Cen Cst F) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F := by
  refine ⟨?_,c.monotonicity,c.singular_stability,c.degenerate_stability⟩
  intro g data a
  exact ⟨c.gradient_sections g data a,c.path_agreement g data a,c.initial_zero g data a,
    c.smooth_approximation g data a,c.pointwise_bounds g data a,c.energy_bound g data a,
    c.degenerate_energy_bound g data a,c.distribution_sign g data a,c.inactive_region_equation g data a⟩

/-- Coherence, obstacle, reaction, equation, and variational properties of one regularized family. -/
structure ShiftedObstacleRegularizedCertificate (p : PParabolic.Exponent) (n : ℕ) (R : ShiftedObstacleRegularizedFamily p n) : Prop where
  /-- The regularized maps have the required sections. -/
  map_sections :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) z.base.maps)
  /-- The regularized path agrees with its state. -/
  path_sections :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolPathAgreement (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) z.base.objects.w z.base.objects.U)
  /-- The regularized derivative has the required specification. -/
  derivative_sections :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     Nonempty (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolDerivativeSpec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ) z.base.objects.w z.base.objects.derivative)
  /-- The path starts from zero. -/
  initial_zero :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     z.base.objects.U (PParabolic.FunctionSpaces.Evolution.initialTime d.T_pos) = 0
  /-- The regularized state lies above the obstacle. -/
  obstacle :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ z.base.maps.P z.base.objects.w y)
  /-- The reaction lies between zero and the positive residual. -/
  reaction_bounds :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        0 ≤ z.c14.reaction y ∧ z.c14.reaction y ≤ max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0)
  /-- The regularized equation holds. -/
  equation :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationLhs d z.base.maps.G z.base.objects.w z.base.objects.derivative =
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolEquationRhs d z.base.maps.P z.c14.reaction
  /-- The reaction and obstacle gap are complementary. -/
  complementarity :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        z.c14.reaction y * (z.base.maps.P z.base.objects.w y - d.psiExtension y) = 0)
  /-- The regularized state satisfies the variational inequality. -/
  variational_inequality :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g)
     (δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p),
     let z := R.solution g data b δ
     let d := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalCData g data b δ
     (∀ v : d.X, (∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, d.psiExtension y ≤ z.base.maps.P v y) →
        0 ≤ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RegSolVIResidual d z.base.maps.P z.base.maps.G
          z.base.objects.w z.base.objects.derivative v)

/-- Expand the existing regularized claims into their nine named fields. -/
def ShiftedObstacleRegularizedCertificate.ofLegacy {p : PParabolic.Exponent} {n : ℕ} {R : ShiftedObstacleRegularizedFamily p n}
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R) : ShiftedObstacleRegularizedCertificate p n R where
  map_sections := by intro g data b δ; exact (h g data b δ).1
  path_sections := by intro g data b δ; exact (h g data b δ).2.1
  derivative_sections := by intro g data b δ; exact (h g data b δ).2.2.1
  initial_zero := by intro g data b δ; exact (h g data b δ).2.2.2.1
  obstacle := by intro g data b δ; exact (h g data b δ).2.2.2.2.1
  reaction_bounds := by intro g data b δ; exact (h g data b δ).2.2.2.2.2.1
  equation := by intro g data b δ; exact (h g data b δ).2.2.2.2.2.2.1
  complementarity := by intro g data b δ; exact (h g data b δ).2.2.2.2.2.2.2.1
  variational_inequality := by intro g data b δ; exact (h g data b δ).2.2.2.2.2.2.2.2

/-- Recover the existing regularized claims on the same family. -/
theorem ShiftedObstacleRegularizedCertificate.toLegacy {p : PParabolic.Exponent} {n : ℕ} {R : ShiftedObstacleRegularizedFamily p n}
    (c : ShiftedObstacleRegularizedCertificate p n R) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R := by
  intro g data b δ
  exact ⟨c.map_sections g data b δ,c.path_sections g data b δ,c.derivative_sections g data b δ,
    c.initial_zero g data b δ,c.obstacle g data b δ,c.reaction_bounds g data b δ,
    c.equation g data b δ,c.complementarity g data b δ,c.variational_inequality g data b δ⟩

/-- Identify the physical path and gradient through regularization in both exponent regimes. -/
structure ShiftedObstacleSmoothPinCertificate (p : PParabolic.Exponent) (n : ℕ) (F : ShiftedObstacleFamily p n) (R : ShiftedObstacleRegularizedFamily p n) : Prop where
  /-- Regularized paths converge uniformly in the singular regime. -/
  singular_path :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
     let w := F.limit g data b.coefficient
     p.val ≤ 2 →
     ∀ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p, Tendsto (fun k => (δs k).val) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
            ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k)) t - w.U t‖ < ε)
  /-- Regularized gradients converge in the singular regime. -/
  singular_gradient :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
     let w := F.limit g data b.coefficient
     p.val ≤ 2 →
     ∀ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p, Tendsto (fun k => (δs k).val) atTop (𝓝 0) →
    Tendsto (fun k => (R.solution g data b (δs k)).maps.G
          (R.solution g data b (δs k)).lim.u) atTop (𝓝 (w.G w.u))
  /-- The singular path and gradient limit is unique. -/
  singular_uniqueness :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
     let w := F.limit g data b.coefficient
     p.val ≤ 2 → ∀ out : PParabolic.FunctionSpaces.Evolution.HPath g.D 0 g.T × Lp (PParabolic.HilbertVec n) p.q g.μ,
     (∀ δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p, Tendsto (fun k => (δs k).val) atTop (𝓝 0) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
          ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T,
            ‖PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b (δs k) (R.solution g data b (δs k)) t - out.1 t‖ < ε) ∧
        Tendsto (fun k => (R.solution g data b (δs k)).maps.G
          (R.solution g data b (δs k)).lim.u) atTop (𝓝 out.2)) → out = (w.U,w.G w.u)
  /-- Every admissible regularized path is the physical path in the degenerate regime. -/
  degenerate_path :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
     let w := F.limit g data b.coefficient
     2 < p.val → ∀ δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
     PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data b δ (R.solution g data b δ) = w.U
  /-- Every admissible regularized gradient is the physical gradient in the degenerate regime. -/
  degenerate_gradient :
    ∀ (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g) (b : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceBackground p g),
     let w := F.limit g data b.coefficient
     2 < p.val → ∀ δ : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p,
     (R.solution g data b δ).maps.G (R.solution g data b δ).lim.u = w.G w.u

/-- Expand the existing smooth-pin claims into their five named fields. -/
def ShiftedObstacleSmoothPinCertificate.ofLegacy {p : PParabolic.Exponent} {n : ℕ} {F : ShiftedObstacleFamily p n} {R : ShiftedObstacleRegularizedFamily p n}
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R) : ShiftedObstacleSmoothPinCertificate p n F R where
  singular_path := by intro g data b; dsimp only; intro hp δs hδ; exact (((h g data b).1 hp).1 δs hδ).1
  singular_gradient := by intro g data b; dsimp only; intro hp δs hδ; exact (((h g data b).1 hp).1 δs hδ).2
  singular_uniqueness := by intro g data b; dsimp only; intro hp out hout; exact ((h g data b).1 hp).2 out hout
  degenerate_path := by intro g data b; dsimp only; intro hp δ; exact ((h g data b).2 hp δ).1
  degenerate_gradient := by intro g data b; dsimp only; intro hp δ; exact ((h g data b).2 hp δ).2

/-- Recover the existing smooth-pin claims on the same physical and regularized families. -/
theorem ShiftedObstacleSmoothPinCertificate.toLegacy {p : PParabolic.Exponent} {n : ℕ} {F : ShiftedObstacleFamily p n} {R : ShiftedObstacleRegularizedFamily p n}
    (c : ShiftedObstacleSmoothPinCertificate p n F R) : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R := by
  intro g data b
  constructor
  · intro hp
    exact ⟨fun δs hδ => ⟨c.singular_path g data b hp δs hδ,c.singular_gradient g data b hp δs hδ⟩,
      c.singular_uniqueness g data b hp⟩
  · intro hp δ; exact ⟨c.degenerate_path g data b hp δ,c.degenerate_gradient g data b hp δ⟩

/-- Positive constants and compatible physical and regularized families with their full certificates. -/
structure ShiftedObstacleCertificate (p : PParabolic.Exponent) (n : ℕ) where
  /-- The common energy constant. -/
  Cen : ℝ
  /-- The common degenerate stability constant. -/
  Cst : ℝ
  /-- The energy constant is positive. -/
  Cen_pos : 0 < Cen
  /-- The stability constant is positive. -/
  Cst_pos : 0 < Cst
  /-- The physical solution family. -/
  family : ShiftedObstacleFamily p n
  /-- The regularized solution family. -/
  regularized : ShiftedObstacleRegularizedFamily p n
  /-- The physical claims on the supplied family and constants. -/
  physical : ShiftedObstaclePhysicalCertificate p n Cen Cst family
  /-- Compatibility of the physical and regularized families. -/
  smoothPin : ShiftedObstacleSmoothPinCertificate p n family regularized
  /-- The regularized claims on the supplied family. -/
  regularizedClaims : ShiftedObstacleRegularizedCertificate p n regularized

/-- Evaluate the physical family supplied by a shifted-obstacle certificate. -/
def shiftedObstacleSolution {p : PParabolic.Exponent} {n : ℕ} (c : ShiftedObstacleCertificate p n)
    (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) : ShiftedObstacleState p g := c.family.limit g data a

/-- Evaluation of a certificate gives exactly its physical family limit. -/
theorem shiftedObstacleSolution_eq {p : PParabolic.Exponent} {n : ℕ} (c : ShiftedObstacleCertificate p n)
    (g : ShiftedObstacleGeometry n) (data : ShiftedObstacleDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) : shiftedObstacleSolution c g data a = c.family.limit g data a := rfl

/-- A shifted-obstacle certificate exists. -/
theorem shiftedObstacleCertificate_exists (p : PParabolic.Exponent) (n : ℕ) : Nonempty (ShiftedObstacleCertificate p n) := by
  obtain ⟨Cen,Cst,hCen,hCst,F,R,hp,hs,hr⟩ := PParabolic.Obstacle.Internal.Legacy.Resolutivity.Obstacle.c30_obstacle_solutions_and_stability p n
  exact ⟨⟨Cen,Cst,hCen,hCst,F,R,ShiftedObstaclePhysicalCertificate.ofLegacy hp,
    ShiftedObstacleSmoothPinCertificate.ofLegacy hs,ShiftedObstacleRegularizedCertificate.ofLegacy hr⟩⟩


end PParabolic
