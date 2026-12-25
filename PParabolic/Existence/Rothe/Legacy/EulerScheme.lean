/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Rothe.Legacy.EulerOperator
public import PParabolic.Analysis.LpDuality.Representation
public import PParabolic.Existence.Rothe.EulerScheme
import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.DualPairingUniqueness
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

noncomputable section

namespace Wiener.Resolutivity.Obstacle

open MeasureTheory
open scoped ENNReal

local instance _root_.PParabolic.Existence.Internal.instEulerScheme215b46ba (p : PParabolic.Exponent) : ENNReal.HolderConjugate p.dual.q p.q :=
  p.holder_conjugate.symm

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeESeminormedAddMonoid {E : Type*}
    [SeminormedAddGroup E] : ESeminormedAddMonoid E := by
  refine ⟨?_, ?_⟩
  · simp [enorm_eq_nnnorm]
  · intro x y
    calc
      ‖x + y‖ₑ = ↑‖x + y‖₊ := enorm_eq_nnnorm _
      _ ≤ ↑(‖x‖₊ + ‖y‖₊) := ENNReal.coe_le_coe.mpr (nnnorm_add_le x y)
      _ = ↑‖x‖₊ + ↑‖y‖₊ := by rw [ENNReal.coe_add]
      _ = ‖x‖ₑ + ‖y‖ₑ := by simp only [enorm_eq_nnnorm]

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeESeminormedAddCommMonoid {E : Type*}
    [NormedAddCommGroup E] : ESeminormedAddCommMonoid E := by
  letI : ESeminormedAddMonoid E :=
    @PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeESeminormedAddMonoid E inferInstance
  exact ⟨fun x y => add_comm x y⟩

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup d.V := by
  have hD : IsOpen d.D := by
    change IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
    exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedAddCommGroup (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup (p := p) (D := d.D) hD

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ d.V := by
  have hD : IsOpen d.D := by
    change IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
    exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedSpace ℝ (PParabolic.MixedGraph p (D := d.D) hD)
  exact PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace (p := p) (D := d.D) hD

instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedAddCommGroup (StrongDual ℝ d.V) :=
  ContinuousLinearMap.toNormedAddCommGroup

instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : NormedSpace ℝ (StrongDual ℝ d.V) := by
  have hD : IsOpen d.D := by
    change IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
    exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  change NormedSpace ℝ (StrongDual ℝ (PParabolic.MixedGraph p (D := d.D) hD))
  exact @ContinuousLinearMap.toNormedSpace ℝ ℝ
    (PParabolic.MixedGraph p (D := d.D) hD) ℝ
    (inferInstance : SeminormedAddCommGroup (PParabolic.MixedGraph p (D := d.D) hD))
    inferInstance inferInstance inferInstance
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_normedSpace (p := p) (D := d.D) hD)
    inferInstance (RingHom.id ℝ) inferInstance ℝ inferInstance inferInstance inferInstance

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeDualContinuousENorm {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : ContinuousENorm (StrongDual ℝ d.V) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

local instance _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeDualESeminormedAddMonoid {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) : ESeminormedAddMonoid (StrongDual ℝ d.V) :=
  @PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeESeminormedAddMonoid (StrongDual ℝ d.V) inferInstance

/-- The source Euler time step `T/N`. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (N : ℕ)
    (_hN : 1 ≤ N) : ℝ :=
  d.T / (N : ℝ)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau_eq_eulerTau {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN = PParabolic.Existence.Internal.Existence.Rothe.eulerTau (↑d : PParabolic.RotheData n p) N hN := rfl

/-- The source time cell `((k-1)τ,kτ]`, indexed from zero in Lean. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (N : ℕ)
    (_hN : 1 ≤ N) (k : Fin N) : Set ℝ :=
  Set.Ioc ((k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N _hN)
    (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N _hN)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_eq_eulerCell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (k : Fin N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k = PParabolic.Existence.Internal.Existence.Rothe.eulerCell (↑d : PParabolic.RotheData n p) N hN k := rfl

private theorem cDataEuler_grid_cover (tau : ℝ) :
    ∀ m : ℕ, ∀ t : ℝ, 0 < t → t ≤ (m : ℝ) * tau →
      ∃ k : Fin m, (k.val : ℝ) * tau < t ∧
        t ≤ ((k.val + 1 : ℕ) : ℝ) * tau :=
  PParabolic.Existence.Internal.Existence.Rothe.euler_grid_cover tau

private theorem cDataEuler_tau_mul_N {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN = d.T := by
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau_eq_eulerTau]
  exact PParabolic.Existence.Internal.Existence.Rothe.euler_tau_mul_N
    (↑d : PParabolic.RotheData n p) N hN

/-- The source cells cover the entire open time interval `(0,T)`. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (t : Set.Ioo (0 : ℝ) d.T) :
    ∃ k : Fin N, t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := div_pos d.T_pos hNpos
  have hmul := Wiener.Resolutivity.Obstacle.cDataEuler_tau_mul_N d N hN
  have htop : t.1 ≤ (N : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := by
    rw [hmul]
    exact t.2.2.le
  obtain ⟨k, hklo, hkhi⟩ :=
    Wiener.Resolutivity.Obstacle.cDataEuler_grid_cover (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) N t.1 t.2.1 htop
  exact ⟨k, hklo, hkhi⟩

/-- The source cells cover the full source interval `(0,T]`, including the
right endpoint of the last cell. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover_Ioc {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (t : Set.Ioc (0 : ℝ) d.T) :
    ∃ k : Fin N, t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := div_pos d.T_pos hNpos
  have hmul := Wiener.Resolutivity.Obstacle.cDataEuler_tau_mul_N d N hN
  have htop : t.1 ≤ (N : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := by
    rw [hmul]
    exact t.2.2
  obtain ⟨k, hklo, hkhi⟩ :=
    Wiener.Resolutivity.Obstacle.cDataEuler_grid_cover (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) N t.1 t.2.1 htop
  exact ⟨k, hklo, hkhi⟩

private theorem cDataEulerCell_other_not_mem {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)
    (k j : Fin N) (hkj : k ≠ j) (t : ℝ)
    (htk : (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN < t ∧
      t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) :
    t ∉ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN j := by
  simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_eq_eulerCell, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau_eq_eulerTau] using
    (PParabolic.Existence.Internal.Existence.Rothe.eulerCell_other_not_mem (↑d) N hN
      (by simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau_eq_eulerTau] using htau)
      k j hkj t (by simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau_eq_eulerTau] using htk))

private theorem cDataEuler_cellwise_const_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) {E : Type*}
    [AddCommMonoid E] (a : Fin N → E) (t : ℝ) (k : Fin N)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
    (htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) :
    (∑ j : Fin N,
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN j).indicator (fun _ : ℝ => a j) t) = a k := by
  simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_eq_eulerCell, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau_eq_eulerTau] using
    (PParabolic.Existence.Internal.Existence.Rothe.euler_cellwise_const_apply (↑d) N hN a t k
      (by simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_eq_eulerCell] using ht)
      (by simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau_eq_eulerTau] using htau))

private theorem cDataEuler_cellwise_fun_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) {E : Type*}
    [AddCommMonoid E] (f : Fin N → ℝ → E) (t : ℝ) (k : Fin N)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)
    (htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) :
    (∑ j : Fin N,
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN j).indicator (f j) t) = f k t := by
  simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_eq_eulerCell, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau_eq_eulerTau] using
    (PParabolic.Existence.Internal.Existence.Rothe.euler_cellwise_fun_apply (↑d) N hN f t k
      (by simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_eq_eulerCell] using ht)
      (by simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau_eq_eulerTau] using htau))

/-- The original forcing `q` belongs to `L^∞` on the product measure. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_memLp {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    MemLp (fun y : PParabolic.Space n × ℝ => d.q y) ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  change MemLp (fun y : PParabolic.Space n × ℝ =>
    (↑d : PParabolic.RotheData n p).q y) ∞
    (PParabolic.Existence.Rothe.productMeasure
      (↑d : PParabolic.RotheData n p))
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_memLp
    (↑d : PParabolic.RotheData n p)

/-- The product-space `L^∞` representative of the original forcing `q`. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_memLp d).toLp (fun y => d.q y)

/-- The product representative is the original forcing from `CData.q`. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[volume.restrict d.Q]
      (d.q : PParabolic.Space n × ℝ → ℝ) := by
  rw [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_ae
    (↑d : PParabolic.RotheData n p)

/-- The bounded source product class is the product representative attached to
the adapted evolution data. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.qProduct_toEvolutionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d =
      PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct
        (↑d : PParabolic.RotheData n p) := by
  apply Lp.ext
  have hc : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (d.q : PParabolic.Space n × ℝ → ℝ) := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure, PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_ae d
  have hg :
      (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct
        (↑d : PParabolic.RotheData n p) : PParabolic.Space n × ℝ → ℝ) =ᵐ[
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] (d.q : PParabolic.Space n × ℝ → ℝ) := by
    change
      (PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct
        (↑d : PParabolic.RotheData n p) : PParabolic.Space n × ℝ → ℝ) =ᵐ[
          PParabolic.Existence.Rothe.productMeasure
            (↑d : PParabolic.RotheData n p)]
        ((↑d : PParabolic.RotheData n p).q : PParabolic.Space n × ℝ → ℝ)
    exact PParabolic.Existence.Internal.Existence.Rothe.eulerQProduct_ae
      (↑d : PParabolic.RotheData n p)
  exact hc.trans hg.symm

/-- The time-dual representative associated with the product representative of
the original forcing `q`. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualCarrier p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6BoundedOutput d.dimension_pos p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_measure_pos d) d.T d.T_pos
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d)

/-- The selected source element is the one attached to the adapted evolution
data. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection_toEvolutionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d = PParabolic.Existence.Internal.Existence.Rothe.eulerQSection
      (↑d : PParabolic.RotheData n p) := by
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection PParabolic.Existence.Internal.Existence.Rothe.eulerQSection
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.qProduct_toEvolutionData d]
  rfl

/-- The selected time-dual representative satisfies the residual-pairing
identity for the product representative of `CData.q`. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection_source {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) := by
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.qProduct_toEvolutionData d, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection_toEvolutionData d]
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerQSection_source
    (↑d : PParabolic.RotheData n p)

/-- The selected source representatives agree by uniqueness of their
residual-pairing characterization. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.qTimeDual_toEvolutionData {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d) =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen
          (↑d : PParabolic.RotheData n p).center
          (↑d : PParabolic.RotheData n p).radius)
        (↑d : PParabolic.RotheData n p).T
        (PParabolic.Existence.Internal.Existence.Rothe.eulerQSection
          (↑d : PParabolic.RotheData n p)) := by
  have hgen := PParabolic.Existence.Internal.Existence.Rothe.eulerQSection_source
    (↑d : PParabolic.RotheData n p)
  rw [← PParabolic.Existence.Internal.Resolutivity.Obstacle.qProduct_toEvolutionData d] at hgen
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6_pairing_unique p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) d.T d.T_pos (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d)
    _ _ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection_source d) hgen

/-- The cell average `P_N f` from the source, for a V-dual-valued section. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V) (k : Fin N) :
    StrongDual ℝ d.V := by
  letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
  letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
  exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ •
    @MeasureTheory.integral ℝ (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
      (inferInstance : MeasurableSpace ℝ)
      ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)) f

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_eq_eulerCellAverage {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN f k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage (↑d : PParabolic.RotheData n p) N hN f k := rfl

/-- The source piecewise-constant path, represented on each source time cell. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarCell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (N : ℕ)
    (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k → d.V :=
  fun _ => u k.succ

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarCell_eq_eulerBarCell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarCell d N hN u k = PParabolic.Existence.Internal.Existence.Rothe.eulerBarCell (↑d : PParabolic.RotheData n p) N hN u k := rfl

/-- The source piecewise-constant path `bar u_N`, represented on its cells. -/
private def cDataEulerBar {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (N : ℕ)
    (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    (k : Fin N) → PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k → d.V :=
  fun k t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarCell d N hN u k t

private theorem cDataEulerBar_eq_eulerBar {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    cDataEulerBar d N hN u =
      PParabolic.Existence.Internal.Existence.Rothe.eulerBar (↑d : PParabolic.RotheData n p)
        N hN u := by
  rfl

/-- The affine interpolation between two source knots, parametrized on `[0,1]`. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (u : Fin (N + 1) → d.V) (k : Fin N) (theta : ℝ) : d.H :=
  PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc) +
    theta • (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u k.succ) -
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc))

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment_eq_eulerHatUnitSegment {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (u : Fin (N + 1) → d.V) (k : Fin N) (theta : ℝ) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k theta =
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment (↑d : PParabolic.RotheData n p) N u k theta := rfl

/-- The affine source path `hat u_N` on one time cell. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (N : ℕ)
    (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) : ℝ → d.H :=
  fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k
    ((t - (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) / PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment_eq_eulerHatSegment {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (k : Fin N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatSegment (↑d : PParabolic.RotheData n p) N hN u k := rfl

/-- The piecewise-affine source path, represented by its affine segment on each
source time cell. -/
private def cDataEulerHat {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (N : ℕ)
    (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    (k : Fin N) → Set.Icc ((k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)
      (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) → d.H :=
  fun k t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k t.1

private theorem cDataEulerHat_eq_eulerHat {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    cDataEulerHat d N hN u =
      PParabolic.Existence.Internal.Existence.Rothe.eulerHat (↑d : PParabolic.RotheData n p)
        N hN u := by
  rfl

/-- The constant derivative on a source affine segment. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSlope {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (N : ℕ)
    (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) : d.H :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ •
    PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u k.succ - u k.castSucc)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSlope_eq_eulerHatSlope {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSlope d N hN u k = PParabolic.Existence.Internal.Existence.Rothe.eulerHatSlope (↑d : PParabolic.RotheData n p) N hN u k := rfl

/-- The source dual derivative `d_N` on one time cell. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (N : ℕ)
    (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) : StrongDual ℝ d.V :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ •
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ - u k.castSucc))

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell_eq_eulerDCell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k = PParabolic.Existence.Internal.Existence.Rothe.eulerDCell (↑d : PParabolic.RotheData n p) N hN u k := rfl

/-- The source derivative path `d_N`, represented by its value on each cell. -/
private def cDataEulerD {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) (N : ℕ)
    (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    (k : Fin N) → PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k → StrongDual ℝ d.V :=
  fun k _ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k

private theorem cDataEulerD_eq_eulerD {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    cDataEulerD d N hN u =
      PParabolic.Existence.Internal.Existence.Rothe.eulerD (↑d : PParabolic.RotheData n p)
        N hN u := by
  rfl

/-- The affine interpolation takes the left knot at parameter zero. -/
private theorem cDataEulerHatUnitSegment_left {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k 0 =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.castSucc) := by
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment_eq_eulerHatUnitSegment]
  exact PParabolic.Existence.Internal.Existence.Rothe.eulerHatUnitSegment_left
    (↑d : PParabolic.RotheData n p) N u k

/-- The affine interpolation takes the right knot at parameter one. -/
private theorem cDataEulerHatUnitSegment_right {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k 1 =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ) := by
  simp [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment]
  rfl

/-- The affine source segment is differentiable with the stated constant
slope, at every time. -/
private theorem cDataEulerHatSegment_hasDerivAt {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (k : Fin N) (t : ℝ) :
    HasDerivAt (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSlope d N hN u k) t := by
  let tau := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN
  let left := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (u k.castSucc)
  let right := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
    (u k.succ)
  let start := (k.val : ℝ) * tau
  have htau : tau ≠ 0 := by
    dsimp [tau, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau]
    exact ne_of_gt (div_pos d.T_pos (by exact_mod_cast hN))
  have htheta :
      HasDerivAt (fun s : ℝ => (s - start) / tau) tau⁻¹ t := by
    simpa [one_div] using ((hasDerivAt_id t).sub_const start).div_const tau
  have hsegment :
      HasDerivAt (fun s : ℝ => left + ((s - start) / tau) • (right - left))
        (tau⁻¹ • (right - left)) t := by
    exact HasDerivAt.const_add left (htheta.smul_const (right - left))
  have hfun : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k =
      (fun s : ℝ => left + ((s - start) / tau) • (right - left)) := by
    funext s
    simp [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment, tau, left, right, start]
    rfl
  rw [hfun]
  change HasDerivAt (fun s : ℝ => left + ((s - start) / tau) • (right - left))
    (tau⁻¹ • PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u k.succ - u k.castSucc)) t
  have hdiff : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      (u k.succ - u k.castSucc) = right - left := by
    dsimp [right, left]
    exact (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)).map_sub _ _
  rw [hdiff]
  exact hsegment

/-- The derivative of each source affine segment is its explicit slope. -/
private theorem cDataEulerHatSegment_deriv {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (k : Fin N) (t : ℝ) :
    deriv (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k) t =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSlope d N hN u k :=
  (cDataEulerHatSegment_hasDerivAt d N hN u k t).deriv

/-- `d_N` is the pivot image of the affine segment derivative. -/
private theorem cDataEulerDCell_eq_pivotHatSlope {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (k : Fin N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSlope d N hN u k) := by
  change (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
      (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ - u k.castSucc)) =
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ •
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
        (u k.succ - u k.castSucc))
  exact ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d).map_smul _ _).symm

/-- The source average `b_N=P_N[B(.,bar u_N)]` on one cell. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) : StrongDual ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ)) k

/-- The source cellwise-constant path `b_N=P_N[B(.,bar u_N)]`. -/
private noncomputable def cDataEulerBN {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    (k : Fin N) → PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k → StrongDual ℝ d.V :=
  fun k _ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k

/-- On each cell, `b_N` is exactly the average of the operator at the value of
`bar u_N` on that cell. -/
private theorem cDataEulerBN_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) (t : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) :
    cDataEulerBN d epsilon he N hN u k t =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (cDataEulerBar d N hN u k t)) k := by
  simp [cDataEulerBN, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage, cDataEulerBar, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarCell]

/-- The piecewise-constant source path has the stated value on every cell. -/
@[simp] theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarCell_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (k : Fin N) (t : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarCell d N hN u k t = u k.succ := rfl

/-- The source cell-average path `P_N f` on the whole real carrier, used as a
representative of its restriction to `(0,T)`. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V) : ℝ → StrongDual ℝ d.V :=
  fun t => ∑ k : Fin N,
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator
      (fun _ : ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN f k) t

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath_eq_eulerPPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (f : ℝ → StrongDual ℝ d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f = PParabolic.Existence.Internal.Existence.Rothe.eulerPPath (↑d : PParabolic.RotheData n p) N hN f := rfl

/-- `P_N f` as a time function on the source interval `(0,T]`. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V) : Set.Ioc (0 : ℝ) d.T → StrongDual ℝ d.V :=
  fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t.1

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource_eq_eulerPSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (f : ℝ → StrongDual ℝ d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN f = PParabolic.Existence.Internal.Existence.Rothe.eulerPSource (↑d : PParabolic.RotheData n p) N hN f := rfl

/-- A real-line representative of the source time function `bar u_N`. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : ℝ → d.V :=
  fun t => ∑ k : Fin N,
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator (fun _ : ℝ => u k.succ) t

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt_eq_eulerBarPathExt {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u =
      PParabolic.Existence.Internal.Existence.Rothe.eulerBarPathExt (↑d : PParabolic.RotheData n p) N hN u := rfl

/-- The actual source time function `bar u_N` on `(0,T]`. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : Set.Ioc (0 : ℝ) d.T → d.V :=
  fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u t.1

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_eq_eulerBarSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource d N hN u =
      PParabolic.Existence.Internal.Existence.Rothe.eulerBarSource (↑d : PParabolic.RotheData n p) N hN u := rfl

/-- The time section `B(.,bar u_N)` on the source interval `(0,T]`. -/
private noncomputable def cDataEulerBAtBarSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    Set.Ioc (0 : ℝ) d.T → StrongDual ℝ d.V :=
  fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource d N hN u t) t.1

/-- A measurable representative of `B(.,bar u_N)` on the whole real line. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    ℝ → StrongDual ℝ d.V :=
  fun t => ∑ k : Fin N,
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ)) t

/-- The actual source time function `b_N=P_N[B(.,bar u_N)]` on `(0,T]`. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    Set.Ioc (0 : ℝ) d.T → StrongDual ℝ d.V :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u)

/-- The common good-time set for the pointwise source Euler operator.  Its
definition uses only the two source coefficients, not a test vector or a
time-section representative selected separately for an input. -/
def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Set ℝ :=
  {t | t ∈ Set.Ioc (0 : ℝ) d.T ∧
    MemLp (fun x : PParabolic.Space n => d.aExtension (x,t)) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
    MemLp (fun x : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) ∞
      (PParabolic.FunctionSpaces.spatialMeasure d.D)}

private theorem cDataEulerAExtensionProduct_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) :
    MemLp d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    infer_instance
  let hQ : IsOpen d.Q := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_open d
  let hcont : ContinuousOn d.aExtension (closure d.Q) :=
    d.aExtension_smooth.continuousOn.mono d.aNeighborhood_contains_closedCylinder
  have hsmQ : AEStronglyMeasurable d.aExtension (volume.restrict d.Q) :=
    (hcont.mono subset_closure).aestronglyMeasurable hQ.measurableSet
  have hsm : AEStronglyMeasurable d.aExtension (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure, PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] using hsmQ
  obtain ⟨C, hC, hbound⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.continuous_norm_bound_of_cData_closure d
    (fun y => ‖d.aExtension y‖) hcont.norm
  refine MemLp.of_bound hsm C ?_
  have hself : ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, y ∈ d.Q := by
    change ∀ᵐ y ∂((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)), y ∈ d.Q
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact self_mem_ae_restrict hQ.measurableSet
  filter_upwards [hself] with y hy
  have hle := hbound y (subset_closure hy)
  simpa only [Real.norm_eq_abs, abs_norm] using hle

/-- The source pointwise operator has one common full-measure set of times
for every pair of graph inputs. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d := by
  let dE : PParabolic.RotheData n p := ↑d
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  letI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  letI : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hgood := PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae dE
  have haSections := PParabolic.Analysis.Internal.ae_memLp_sections p (Wiener.Resolutivity.Obstacle.cDataEulerAExtensionProduct_memLp d)
  filter_upwards [hgood, haSections] with t ht hasec
  rcases ht with ⟨htIoc, hcoeff, _, _, _, _, _, _⟩
  refine ⟨htIoc, hasec, ?_⟩
  have hD : dE.D = d.D := rfl
  rw [hD] at hcoeff
  have hcoeff' : MemLp (fun x : PParabolic.Space n => dE.coefficient (x,t)) ∞
      (PParabolic.FunctionSpaces.spatialMeasure d.D) := hcoeff
  change MemLp (fun x : PParabolic.Space n =>
    max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d (x,t)) 0) ∞ (PParabolic.FunctionSpaces.spatialMeasure d.D)
  exact hcoeff'

/-- The literal fixed-time flux has a spatial dual density at every common
good time. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_memLp {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (v : d.V) :
    MemLp (fun x => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  have hflux := PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p d.delta
    (by
      intro hp
      have hrange := d.delta_range
      rw [if_neg (not_le_of_gt hp)] at hrange
      exact hrange)
    (fun x => d.aExtension (x,t)) (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x)
    ht.2.1 (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v)) (0 : ℝ) (1 : ℝ)
  exact hflux.1

/-- The flux at a common good time, represented in its spatial Lp dual. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (v : d.V) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_memLp d t ht v).toLp _

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (v : d.V) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure d.D] fun x =>
        PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x) := by
  change ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_memLp d t ht v).toLp
      (fun x => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x)) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure d.D] _
  exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_memLp d t ht v).coeFn_toLp

/-- The capped-penalty dual density at a common good time. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (v : d.V) :
    Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let h := fun x : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)
  let psi := fun x : PParabolic.Space n => d.psiExtension (x,t)
  let hD : IsOpen d.D := by
    change IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
    exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let u := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v
  have hpsi : AEStronglyMeasurable psi (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    have hc : Continuous psi := by
      dsimp [psi]
      exact d.psiExtension_smooth.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact hc.measurable.aestronglyMeasurable
  have hraw := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top p epsilon he h psi ht.2.2 hpsi u
  exact (hraw.mono_exponent le_top).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (v : d.V) :
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht v : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure d.D] PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon
        (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) (fun x => d.psiExtension (x,t))
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v) := by
  let h := fun x : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)
  let psi := fun x : PParabolic.Space n => d.psiExtension (x,t)
  let hD : IsOpen d.D := by
    change IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
    exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let u := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  have hpsi : AEStronglyMeasurable psi (PParabolic.FunctionSpaces.spatialMeasure d.D) := by
    have hc : Continuous psi := by
      dsimp [psi]
      exact d.psiExtension_smooth.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact hc.measurable.aestronglyMeasurable
  have hraw := PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw_memLp_top p epsilon he h psi ht.2.2 hpsi u
  change (((hraw.mono_exponent le_top).toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u) :
    Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure d.D)) : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure d.D] PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon h psi u
  exact (hraw.mono_exponent le_top).coeFn_toLp

/-- The spatial penalty action on the graph value. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyActionAtTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (v : d.V) : StrongDual ℝ d.V :=
  (PParabolic.Analysis.Internal.LpDuality.integralPairing p
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht v)).comp
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
      (by
        change IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
        exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius))

/-- The pointwise source operator on its common good-time set. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (v : d.V) : StrongDual ℝ d.V := by
  let F : StrongDual ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxAction d
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v)
  let P : StrongDual ℝ d.V :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyActionAtTime d epsilon he t ht v
  exact F + P

private theorem cDataEulerCommonPenaltyActionAtTime_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (v w : d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyActionAtTime d epsilon he t ht v w =
      PParabolic.Analysis.Internal.LpDuality.integralPairing p
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht v)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
          (by
            change IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
            exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) := rfl

private theorem cDataEulerCommonBAtTime_apply_add {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (v w : d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v w =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxAction d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v) w +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyActionAtTime d epsilon he t ht v w := by
  rfl

/-- At every common good time the source operator pairs with every source
test by the displayed spatial formula, simultaneously in both graph inputs. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_apply {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d) (v w : d.V) :
    Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t)
        (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v w =
        ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure d.D
  let _ : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let flux := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime d t ht v
  let penalty := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime d epsilon he t ht v
  have hD : IsOpen d.D := by
    change IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
    exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius
  let value := PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD w
  let rawPenalty := fun x : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyRaw p epsilon
    (fun x => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (x,t)) (fun x => d.psiExtension (x,t))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p hD v) x
  have hfluxAe := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonFluxAtTime_ae d t ht v
  have hfluxInt : Integrable (fun x : PParabolic.Space n =>
      inner ℝ (flux x) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)) μ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp flux)
      (Lp.memLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w))
  have hpenInt : Integrable (fun x : PParabolic.Space n => penalty x * value x) μ :=
    (Lp.memLp penalty).integrable_mul (Lp.memLp value)
  have hpenAe : (penalty : PParabolic.Space n → ℝ) =ᵐ[μ] rawPenalty := by
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyAtTime_ae d epsilon he t ht v
  have hraw : ∀ x : PParabolic.Space n,
      rawPenalty x = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
          d.psiExtension (x,t)) := by
    intro x
    change PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon
      (fun y : PParabolic.Space n => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d (y,t)) x
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
        d.psiExtension (x,t)) = _
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source]
    rfl
  have hpenRawInt : Integrable (fun x : PParabolic.Space n => rawPenalty x * value x) μ := by
    apply hpenInt.congr
    filter_upwards [hpenAe] with x hx
    rw [← hx]
  have hfluxRawInt : Integrable (fun x : PParabolic.Space n =>
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)) μ := by
    apply hfluxInt.congr
    filter_upwards [hfluxAe] with x hx
    exact congrArg (fun z : PParabolic.HilbertVec n =>
      inner ℝ z (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)) hx
  have hsumInt : Integrable
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t) μ := by
    apply hfluxInt.add hpenRawInt |>.congr
    filter_upwards [hfluxAe] with x hx
    change inner ℝ (flux x) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) +
        rawPenalty x * value x = _
    have hfluxpoint : inner ℝ (flux x) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) =
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) :=
      congrArg (fun z : PParabolic.HilbertVec n =>
        inner ℝ z (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)) hx
    have hpenpoint : rawPenalty x * value x =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
            d.psiExtension (x,t)) *
          PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x :=
      congrArg₂ (fun a b : ℝ => a * b) (hraw x) rfl
    calc
      inner ℝ (flux x) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) +
          rawPenalty x * value x =
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
              d.psiExtension (x,t)) *
            PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x := by
        exact congrArg₂ (fun a b : ℝ => a + b) hfluxpoint hpenpoint
      _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x := rfl
  refine ⟨hsumInt, ?_⟩
  have hfluxPair : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxAction d flux w =
      ∫ x, inner ℝ
        (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) ∂μ := by
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxAction_apply]
    apply integral_congr_ae
    filter_upwards [hfluxAe] with x hx
    exact congrArg (fun z : PParabolic.HilbertVec n =>
      inner ℝ z (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x)) hx
  have hpenPair : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyActionAtTime d epsilon he t ht v w =
      ∫ x, rawPenalty x * value x ∂μ := by
    calc
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyActionAtTime d epsilon he t ht v w =
          PParabolic.Analysis.Internal.LpDuality.integralPairing p penalty
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (D := d.D)
              (by
                change IsOpen (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain d.center d.radius)
                exact PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w) := rfl
      _ = ∫ x, penalty x * value x ∂μ := by
        exact PParabolic.Analysis.Internal.LpDuality.integralPairing_apply p penalty value
      _ = ∫ x, rawPenalty x * value x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hpenAe] with x hx
        rw [← hx]
  calc
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v w =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSpatialFluxAction d flux w +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonPenaltyActionAtTime d epsilon he t ht v w := by
      exact Wiener.Resolutivity.Obstacle.cDataEulerCommonBAtTime_apply_add d epsilon he t ht v w
    _ = (∫ x, inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) ∂μ) +
          ∫ x, rawPenalty x * value x ∂μ :=
      congrArg₂ (fun a b : ℝ => a + b) hfluxPair hpenPair
    _ = ∫ x, inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) +
          rawPenalty x * value x ∂μ := by
      exact (integral_add hfluxRawInt hpenRawInt).symm
    _ = ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      calc
        inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) +
            rawPenalty x * value x =
          inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x,t)
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x)) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d w x) +
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x,t)
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
                d.psiExtension (x,t)) *
              PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x := by
          exact congrArg₂ (fun a b : ℝ => a + b) rfl
            (congrArg₂ (fun a b : ℝ => a * b) (hraw x) rfl)
        _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x := rfl

/-- The single affine interpolation path through all source knots, extended
constantly outside `[0,T]` for its real-variable derivative. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : ℝ → d.H := by
  classical
  exact fun t => if ht0 : t ≤ 0 then
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u ⟨0, by omega⟩ 0
    else if htT : d.T ≤ t then
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u ⟨N - 1, by omega⟩ 1
    else
      ∑ k : Fin N,
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k) t

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_eq_eulerHatPathExt {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u =
      PParabolic.Existence.Internal.Existence.Rothe.eulerHatPathExt (↑d : PParabolic.RotheData n p) N hN u := rfl

/-- The source piecewise-affine path `hat u_N` on `[0,T]`. -/
private noncomputable def cDataEulerHatSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : Set.Icc (0 : ℝ) d.T → d.H :=
  fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.1

/-- The real-variable representative of the derivative path `d_N=j(hat u_N')`.
Only its values on `(0,T)` matter. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : ℝ → StrongDual ℝ d.V :=
  fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (deriv (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) t)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath_eq_eulerDPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d N hN u = PParabolic.Existence.Internal.Existence.Rothe.eulerDPath (↑d : PParabolic.RotheData n p) N hN u := rfl

/-- The source derivative path `d_N=j(hat u_N')` on `(0,T)`. -/
private noncomputable def cDataEulerDerivativeSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : Set.Ioo (0 : ℝ) d.T → StrongDual ℝ d.V :=
  fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d N hN u t.1

/-- The source convention for `d_N`: the cell increment on every
right-closed cell, extended by zero outside the union of cells. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : ℝ → StrongDual ℝ d.V :=
  fun t => ∑ k : Fin N,
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator
      (fun _ : ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k) t

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath_eq_eulerDStepPath {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u =
      PParabolic.Existence.Internal.Existence.Rothe.eulerDStepPath (↑d : PParabolic.RotheData n p) N hN u := rfl

/-- The assembled source derivative path on `(0,T]`. -/
noncomputable def _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : Set.Ioc (0 : ℝ) d.T → StrongDual ℝ d.V :=
  fun t => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u t.1

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource_eq_eulerDSource {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource d N hN u =
      PParabolic.Existence.Internal.Existence.Rothe.eulerDSource (↑d : PParabolic.RotheData n p) N hN u := rfl

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k := by
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath
  exact Wiener.Resolutivity.Obstacle.cDataEuler_cellwise_const_apply d N hN _ t k ht
    (div_pos d.T_pos (by exact_mod_cast hN))

private theorem cDataEulerDSource_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) (t : Set.Ioc (0 : ℝ) d.T)
    (ht : t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource d N hN u t =
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
        (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ - u k.castSucc)) := by
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath_cell d N hN u k t.1 ht

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (f : ℝ → StrongDual ℝ d.V)
    (k : Fin N) (t : ℝ) (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN f k := by
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath
  exact Wiener.Resolutivity.Obstacle.cDataEuler_cellwise_const_apply d N hN _ t k ht
    (div_pos d.T_pos (by exact_mod_cast hN))

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (f : ℝ → StrongDual ℝ d.V)
    (k : Fin N) (t : Set.Ioc (0 : ℝ) d.T)
    (ht : t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN f t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN f k :=
  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath_cell d N hN f k t.1 ht

private theorem cDataEulerPPath_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (f : ℝ → StrongDual ℝ d.V) :
    Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN f) (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  classical
  have hμ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hterm : ∀ k : Fin N,
      Integrable ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator
        (fun _ : ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN f k))
        (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    intro k
    have hconst : Integrable
        (fun _ : ℝ => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN f k)
        (PParabolic.FunctionSpaces.timeMeasure d.T) := by
      exact @integrable_const ℝ (StrongDual ℝ d.V) _ (PParabolic.FunctionSpaces.timeMeasure d.T)
        inferInstance hμ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN f k)
    exact hconst.indicator (by
      unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell
      exact measurableSet_Ioc)
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath
  exact integrable_finsetSum Finset.univ (fun k _ => hterm k)

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (k : Fin N) (t : Set.Ioc (0 : ℝ) d.T)
    (ht : t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource d N hN u t = u k.succ := by
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt
  exact Wiener.Resolutivity.Obstacle.cDataEuler_cellwise_const_apply d N hN _ t.1 k ht
    (div_pos d.T_pos (by exact_mod_cast hN))

private theorem cDataEulerBarPathExt_stronglyMeasurable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    StronglyMeasurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) := by
  classical
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ =>
    stronglyMeasurable_const.indicator measurableSet_Ioc

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath_cell {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u t =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t := by
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath
  exact Wiener.Resolutivity.Obstacle.cDataEuler_cellwise_fun_apply d N hN _ t k ht
    (div_pos d.T_pos (by exact_mod_cast hN))

private theorem cDataEulerBAtBarPath_integrable {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u)
      (PParabolic.FunctionSpaces.timeMeasure d.T) := by
  classical
  have hterm : ∀ k : Fin N,
      Integrable ((PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k).indicator
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ)))
        (PParabolic.FunctionSpaces.timeMeasure d.T) := by
    intro k
    exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_integrable d epsilon he (u k.succ)).indicator (by
      unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell
      exact measurableSet_Ioc)
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath
  exact integrable_finsetSum Finset.univ (fun k _ => hterm k)

private theorem cDataEulerBAtBarSource_eq_path {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (t : Set.Ioc (0 : ℝ) d.T) :
    cDataEulerBAtBarSource d epsilon he N hN u t =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u t.1 := by
  obtain ⟨k, hcell⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover_Ioc d N hN t
  rw [cDataEulerBAtBarSource, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_cell d N hN u k t hcell,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath_cell d epsilon he N hN u k t.1 hcell]

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (k : Fin N) (t : Set.Ioc (0 : ℝ) d.T)
    (ht : t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource d epsilon he N hN u t =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) k := by
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource_cell d N hN
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) k t ht

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) (t : ℝ)
    (ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) (htT : t < d.T) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := div_pos d.T_pos hNpos
  change (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN < t ∧
      t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN at ht
  have htk : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k := by
    change (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN < t ∧
      t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN
    exact ht
  have ht0 : 0 < t := by
    have hk0 : 0 ≤ (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN :=
      mul_nonneg (Nat.cast_nonneg _) htau.le
    linarith
  unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt
  simp only [dif_neg (not_le_of_gt ht0), dif_neg (not_le_of_gt htT)]
  exact Wiener.Resolutivity.Obstacle.cDataEuler_cellwise_fun_apply d N hN _ t k htk htau

private theorem cDataEulerHatSource_restrict {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (t : Set.Icc (0 : ℝ) d.T) :
    cDataEulerHatSource d N hN u t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.1 := rfl

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_atKnot {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (j : Fin (N + 1)) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u ((j.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := div_pos d.T_pos hNpos
  have hmul := Wiener.Resolutivity.Obstacle.cDataEuler_tau_mul_N d N hN
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    subst j
    have htime0 : ((0 : Fin (N + 1)).val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN = 0 := by
      simp
    have hpath : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u 0 =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u ⟨0, by omega⟩ 0 := by
      unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt
      simp only [dif_pos (show (0 : ℝ) ≤ 0 from le_rfl)]
    rw [htime0]
    have hfin : (⟨0, by omega⟩ : Fin N).castSucc = (0 : Fin (N + 1)) := by
      apply Fin.ext
      rfl
    change PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u 0 =
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u 0)
    rw [hpath, Wiener.Resolutivity.Obstacle.cDataEulerHatUnitSegment_left]
    exact congrArg
      (fun i : Fin (N + 1) =>
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u i)) hfin
  · by_cases hjN : j.val = N
    · have hj : j = Fin.last N := Fin.ext hjN
      subst j
      have hlastval : (Fin.last N).val = N := rfl
      have htime : ((Fin.last N).val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN = d.T := by
        rw [hlastval]
        exact hmul
      have hpath : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u d.T =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u ⟨N - 1, by omega⟩ 1 := by
        unfold PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt
        simp only [dif_neg (not_le_of_gt d.T_pos), dif_pos (le_rfl : d.T ≤ d.T)]
      have hpath_at_time :
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u
              (((Fin.last N).val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u ⟨N - 1, by omega⟩ 1 := by
        exact (congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) htime).trans hpath
      have hfin : (⟨N - 1, by omega⟩ : Fin N).succ = Fin.last N := by
        apply Fin.ext
        simp only [Fin.val_succ, Fin.val_last]
        omega
      have hright : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u ⟨N - 1, by omega⟩ 1 =
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u (⟨N - 1, by omega⟩ : Fin N).succ) :=
        Wiener.Resolutivity.Obstacle.cDataEulerHatUnitSegment_right d N u ⟨N - 1, by omega⟩
      have hlast :
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u (⟨N - 1, by omega⟩ : Fin N).succ) =
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u (Fin.last N)) :=
        congrArg
          (fun i : Fin (N + 1) =>
            PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u i)) hfin
      exact hpath_at_time.trans (hright.trans hlast)
    · have hjpos : 0 < j.val := by omega
      have hjlt : j.val < N := by omega
      let k : Fin N := ⟨j.val - 1, by omega⟩
      have hkval : k.val + 1 = j.val := by dsimp [k]; omega
      have hkvalR : ((k.val + 1 : ℕ) : ℝ) = (j.val : ℝ) := by
        exact_mod_cast hkval
      have hcell : (j.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN ∈
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k := by
        change (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN <
            (j.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN ∧
          (j.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN ≤
            ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN
        constructor
        · have hklt : k.val < j.val := by omega
          exact mul_lt_mul_of_pos_right (by exact_mod_cast hklt) htau
        · rw [hkvalR]
      have htT : (j.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN < d.T := by
        rw [← hmul]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hjlt) htau
      have hpath := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_cell d N hN u k _ hcell htT
      have hparam :
          ((j.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN -
            (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) /
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN = 1 := by
        rw [← hkvalR]
        calc
          (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN -
              (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) /
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN / PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := by
              congr 1; push_cast; ring
          _ = 1 := div_self (ne_of_gt htau)
      have hksucc : k.succ = j := by
        apply Fin.ext
        dsimp [k]
        omega
      rw [hpath]
      have hright : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k 1 =
          PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ) :=
        Wiener.Resolutivity.Obstacle.cDataEulerHatUnitSegment_right d N u k
      have hfirst : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k
          (((j.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN -
            (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) /
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k 1 :=
        congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k) hparam
      have hlast : PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
          (u k.succ) = PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j) :=
        congrArg
          (fun i : Fin (N + 1) =>
            PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u i)) hksucc
      exact hfirst.trans (hright.trans hlast)

private theorem cDataEulerHatUnitSegment_glue {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (u : Fin (N + 1) → d.V)
    (k : Fin N) (hk : k.val + 1 < N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k 1 =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u (⟨k.val + 1, hk⟩ : Fin N) 0 := by
  rw [cDataEulerHatUnitSegment_right, cDataEulerHatUnitSegment_left]
  have hfin : k.succ = (⟨k.val + 1, hk⟩ : Fin N).castSucc := by
    apply Fin.ext
    rfl
  exact congrArg
    (fun i : Fin (N + 1) =>
      PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u i)) hfin

private theorem cDataEulerHatPathExt_hasDerivAt {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) (t : ℝ)
    (ht : t ∈ Set.Ioo ((k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)
      (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)) :
    HasDerivAt (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSlope d N hN u k) t := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htau : 0 < PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := div_pos d.T_pos hNpos
  have hmul := cDataEuler_tau_mul_N d N hN
  change (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN < t ∧
      t < ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN at ht
  have hupperIndex : k.val + 1 ≤ N := Nat.succ_le_of_lt k.isLt
  have hupperIndexR : ((k.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hupperIndex
  have hupperT : ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN ≤ d.T := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right hupperIndexR htau.le
  have htT : t < d.T := lt_of_lt_of_le ht.2 hupperT
  have hevent : ∀ᶠ s in nhds t,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u s = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hscell : s ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k := by
      change (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN < s ∧
        s ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN
      exact ⟨hs.1, le_of_lt hs.2⟩
    have hsT : s < d.T := lt_of_lt_of_le hs.2 hupperT
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_cell d N hN u k s hscell hsT
  exact (cDataEulerHatSegment_hasDerivAt d N hN u k t).congr_of_eventuallyEq hevent

private theorem cDataEulerHatPathExt_deriv_ae_cell {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) (k : Fin N) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k →
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d N hN u t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k := by
  have hnot : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      t ≠ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := by
    rw [ae_iff]
    simp [PParabolic.FunctionSpaces.timeMeasure, measure_singleton]
  filter_upwards [hnot] with t hne
  intro htcell
  change (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN < t ∧
    t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN at htcell
  have htupper : t < ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN :=
    lt_of_le_of_ne htcell.2 hne
  have hder := cDataEulerHatPathExt_hasDerivAt d N hN u k t
    ⟨htcell.1, htupper⟩
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath, hder.deriv]
  exact (cDataEulerDCell_eq_pivotHatSlope d N hN u k).symm

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_differentiable_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∃ k : Fin N,
        t ∈ Set.Ioo ((k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)
          (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) ∧
        HasDerivAt (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSlope d N hN u k) t := by
  have hnot_each : ∀ k : Fin N, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      t ≠ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN := by
    intro k
    rw [ae_iff]
    simp [PParabolic.FunctionSpaces.timeMeasure, measure_singleton]
  have hnot_all : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ k : Fin N,
      t ≠ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN :=
    ae_all_iff.mpr hnot_each
  have hsource : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, t ∈ Set.Ioo (0 : ℝ) d.T :=
    self_mem_ae_restrict measurableSet_Ioo
  filter_upwards [hnot_all, hsource] with t hnot ht
  obtain ⟨k, hcell⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover d N hN ⟨t, ht.1, ht.2⟩
  change (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN < t ∧
    t ≤ ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN at hcell
  have htupper : t < ((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN :=
    lt_of_le_of_ne hcell.2 (hnot k)
  refine ⟨k, ⟨hcell.1, htupper⟩, ?_⟩
  exact Wiener.Resolutivity.Obstacle.cDataEulerHatPathExt_hasDerivAt d N hN u k t ⟨hcell.1, htupper⟩

/-- The right-closed representative is the pivot of the derivative of the
same affine path almost everywhere. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath_eq_deriv_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (deriv (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) t) := by
  filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_differentiable_ae d N hN u] with t h
  obtain ⟨k, ht, hder⟩ := h
  have hc : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k := ⟨ht.1, ht.2.le⟩
  calc
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k :=
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath_cell d N hN u k t hc
    _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSlope d N hN u k) :=
      Wiener.Resolutivity.Obstacle.cDataEulerDCell_eq_pivotHatSlope d N hN u k
    _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (deriv (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) t) :=
      congrArg (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d) hder.deriv.symm

/-- The assembled source path agrees with the pivot of the affine-path
classical derivative at almost every source time. -/
private theorem cDataEulerDSource_eq_deriv_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ Set.Ioc (0 : ℝ) d.T,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource d N hN u ⟨t, ht⟩ =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (deriv (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) t) := by
  filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath_eq_deriv_ae d N hN u] with t ht
  intro htime
  exact ht

/-- The common good-time set gives the spatial source formula simultaneously
for every pair of graph inputs. -/
private theorem cDataEulerCommonPairing_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∃ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        ∀ v w : d.V,
          Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t)
            (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v w =
            ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D := by
  filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d] with t ht
  refine ⟨ht, ?_⟩
  intro v w
  exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_apply d epsilon he t ht v w


/-- The pointwise source operator is represented by the common-time operator
for almost every time, for each input; the common source formula itself is
valid for all inputs on the one previously fixed good-time set. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_eq_operator_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) (v : d.V) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t := by
  filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_aePairing d epsilon he v]
    with t ht hp
  intro htime
  apply ContinuousLinearMap.ext
  intro w
  calc
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t htime v w =
        ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x
          ∂PParabolic.FunctionSpaces.spatialMeasure d.D :=
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_apply d epsilon he t htime v w).2
    _ = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t w := (hp w).2.symm

/-- The literal source Euler scheme relation: `u₀=0` and the displayed
V-dual equation on every source time cell. -/
private def cDataEulerSchemeRelation {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (N : ℕ) (hN : 1 ≤ N)
    (u : Fin (N + 1) → d.V) : Prop :=
  u 0 = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerU0 d ∧ ∀ k : Fin N,
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k +
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k

/-- All source identities and the exact scheme relation for the Euler data. -/
private theorem cDataEulerSchemeData_core_spec {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    ((∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∃ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        ∀ v w : d.V,
          Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t)
            (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v w =
            ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
    (∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t)) ∧
    (∀ y : PParabolic.Space n × ℝ, ∀ s : ℝ,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s =
        -max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 * min (max (-s) 0 / epsilon) 1) ∧
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN = d.T / (N : ℝ) ∧
    (∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k =
      Set.Ioc ((k.val : ℝ) * (d.T / (N : ℝ)))
        (((k.val + 1 : ℕ) : ℝ) * (d.T / (N : ℝ)))) ∧
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[volume.restrict d.Q]
      (d.q : PParabolic.Space n × ℝ → ℝ) ∧
    PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) ∧
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerU0 d = (0 : d.V) ∧
    (∀ f : ℝ → StrongDual ℝ d.V, ∀ k : Fin N,
      letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
      letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN f k =
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ •
          @MeasureTheory.integral ℝ (StrongDual ℝ d.V)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
            (inferInstance : MeasurableSpace ℝ)
            ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)) f) ∧
    (∀ k : Fin N, ∀ t : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      cDataEulerBar d N hN u k t = u k.succ) ∧
    (∀ k : Fin N, ∀ t : ℝ,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k
          ((t - (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) / PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)) ∧
    (∀ k : Fin N, ∀ t : Set.Icc ((k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)
        (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN),
      cDataEulerHat d N hN u k t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k t.val) ∧
    (∀ k : Fin N,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k 0 =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc) ∧
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k 1 =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)) ∧
    (∀ k : Fin N, ∀ t : ℝ,
      HasDerivAt (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSlope d N hN u k) t) ∧
    (∀ k : Fin N, ∀ t : ℝ,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (deriv (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k) t)) ∧
    (∀ k : Fin N,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k =
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.succ - u k.castSucc))) ∧
    (∀ k : Fin N, ∀ t : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      cDataEulerBN d epsilon he N hN u k t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (cDataEulerBar d N hN u k t)) k) ∧
    (cDataEulerSchemeRelation d epsilon he N hN u ↔
      (u 0 = (0 : d.V) ∧ ∀ k : Fin N,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ)) k =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k)) := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact cDataEulerCommonPairing_ae d epsilon he
    · intro v
      exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_eq_operator_ae d epsilon he v
  · intro y s
    rfl
  · intro k
    rfl
  · exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_ae d
  · exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection_source d
  · intro f k
    rfl
  · intro k t
    rfl
  · intro k t
    rfl
  · intro k t
    rfl
  · intro k
    exact ⟨cDataEulerHatUnitSegment_left d N u k,
      cDataEulerHatUnitSegment_right d N u k⟩
  · exact cDataEulerHatSegment_hasDerivAt d N hN u
  · intro k t
    rw [cDataEulerHatSegment_deriv]
    exact cDataEulerDCell_eq_pivotHatSlope d N hN u k
  · intro k
    rfl
  · exact cDataEulerBN_cell d epsilon he N hN u
  · rfl


/-- The complete source Euler data, with all time functions living on the
source interval carriers and the affine path glued through its knots. -/
private theorem cDataEulerSchemeData_spec {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
(    ((∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∃ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        ∀ v w : d.V,
          Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t)
            (PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v w =
            ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x
              ∂PParabolic.FunctionSpaces.spatialMeasure d.D) ∧
    (∀ v : d.V, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t ht v =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v t)) ∧
    (∀ y : PParabolic.Space n × ℝ, ∀ s : ℝ,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s =
        -max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0 * min (max (-s) 0 / epsilon) 1) ∧
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN = d.T / (N : ℝ) ∧
    (∀ k : Fin N, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k =
      Set.Ioc ((k.val : ℝ) * (d.T / (N : ℝ)))
        (((k.val + 1 : ℕ) : ℝ) * (d.T / (N : ℝ)))) ∧
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[volume.restrict d.Q]
      (d.q : PParabolic.Space n × ℝ → ℝ) ∧
    PParabolic.Existence.Internal.sourceA6ResidualPairing p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d)
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) ∧
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerU0 d = (0 : d.V) ∧
    (∀ f : ℝ → StrongDual ℝ d.V, ∀ k : Fin N,
      letI : NormedAddCommGroup (StrongDual ℝ d.V) :=
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d
      letI : NormedSpace ℝ (StrongDual ℝ d.V) :=
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN f k =
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ •
          @MeasureTheory.integral ℝ (StrongDual ℝ d.V)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedAddCommGroup d)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphDualNormedSpace d)
            (inferInstance : MeasurableSpace ℝ)
            ((PParabolic.FunctionSpaces.timeMeasure d.T).restrict (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k)) f) ∧
    (∀ k : Fin N, ∀ t : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      cDataEulerBar d N hN u k t = u k.succ) ∧
    (∀ k : Fin N, ∀ t : ℝ,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k
          ((t - (k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) / PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)) ∧
    (∀ k : Fin N, ∀ t : Set.Icc ((k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)
        (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN),
      cDataEulerHat d N hN u k t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k t.val) ∧
    (∀ k : Fin N,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k 0 =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.castSucc) ∧
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k 1 =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u k.succ)) ∧
    (∀ k : Fin N, ∀ t : ℝ,
      HasDerivAt (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k)
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSlope d N hN u k) t) ∧
    (∀ k : Fin N, ∀ t : ℝ,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (deriv (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k) t)) ∧
    (∀ k : Fin N,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k =
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
            (u k.succ - u k.castSucc))) ∧
    (∀ k : Fin N, ∀ t : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k,
      cDataEulerBN d epsilon he N hN u k t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (cDataEulerBar d N hN u k t)) k) ∧
    ((u 0 = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerU0 d ∧ ∀ k : Fin N,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k +
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
              (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k) ↔
      (u 0 = (0 : d.V) ∧ ∀ k : Fin N,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ)) k =
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
              (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceA6TimeDualUnderlying p
                (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQSection d)) k))) ∧
    (∀ t : Set.Ioc (0 : ℝ) d.T,
      ∃ k : Fin N, t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k) ∧
    (∀ f : ℝ → StrongDual ℝ d.V, ∀ k : Fin N,
      ∀ t : Set.Ioc (0 : ℝ) d.T, t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k →
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN f t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN f k) ∧
    (∀ k : Fin N, ∀ t : Set.Ioc (0 : ℝ) d.T,
      t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k →
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource d N hN u t = u k.succ) ∧
    StronglyMeasurable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarPathExt d N hN u) ∧
    (∀ t : Set.Icc (0 : ℝ) d.T,
      cDataEulerHatSource d N hN u t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t.1) ∧
    (∀ k : Fin N, ∀ t : ℝ, t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k → t < d.T →
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSegment d N hN u k t) ∧
    (∀ j : Fin (N + 1),
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u ((j.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) =
        PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (u j)) ∧
    (∀ k : Fin N, ∀ hk : k.val + 1 < N,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u k 1 =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatUnitSegment d N u (⟨k.val + 1, hk⟩ : Fin N) 0) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∃ k : Fin N,
        t ∈ Set.Ioo ((k.val : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)
          (((k.val + 1 : ℕ) : ℝ) * PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN) ∧
        HasDerivAt (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u)
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatSlope d N hN u k) t) ∧
    (∀ t : Set.Ioo (0 : ℝ) d.T,
      cDataEulerDerivativeSource d N hN u t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (deriv (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) t.1)) ∧
    (∀ k : Fin N, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k →
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d N hN u t =
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u k.succ - u k.castSucc))) ∧
    (∀ v : d.V, Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v)
      (PParabolic.FunctionSpaces.timeMeasure d.T)) ∧
    Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u)
      (PParabolic.FunctionSpaces.timeMeasure d.T) ∧
    (∀ t : Set.Ioc (0 : ℝ) d.T,
      cDataEulerBAtBarSource d epsilon he N hN u t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u t.1) ∧
    (∀ t : Set.Ioc (0 : ℝ) d.T,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource d epsilon he N hN u t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource d N hN (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) t) ∧
    Integrable (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPPath d N hN
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u)) (PParabolic.FunctionSpaces.timeMeasure d.T) ∧
    (∀ k : Fin N, ∀ t : Set.Ioc (0 : ℝ) d.T,
      t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k →
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource d epsilon he N hN u t =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) k) ∧
    (∀ k : Fin N, ∀ t : Set.Ioc (0 : ℝ) d.T,
      t.1 ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k →
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource d N hN u t =
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
            (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
              (u k.succ - u k.castSucc))) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath d N hN u t =
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (deriv (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) t)) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∀ ht : t ∈ Set.Ioc (0 : ℝ) d.T,
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDSource d N hN u ⟨t, ht⟩ =
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d (deriv (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt d N hN u) t)) := by
  refine ⟨cDataEulerSchemeData_core_spec d epsilon he N hN u, ?_⟩
  refine ⟨PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover_Ioc d N hN, ?_⟩
  refine ⟨?_, ?_⟩
  · intro f k t ht
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPSource_cell d N hN f k t ht
  · refine ⟨PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBarSource_cell d N hN u, ?_⟩
    refine ⟨cDataEulerBarPathExt_stronglyMeasurable d N hN u, ?_⟩
    refine ⟨cDataEulerHatSource_restrict d N hN u, ?_⟩
    refine ⟨?_, ?_⟩
    · intro k t ht htT
      exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_cell d N hN u k t ht htT
    · refine ⟨PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_atKnot d N hN u, ?_⟩
      refine ⟨?_, ?_⟩
      · intro k hk
        exact cDataEulerHatUnitSegment_glue d N u k hk
      · refine ⟨PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerHatPathExt_differentiable_ae d N hN u, ?_⟩
        refine ⟨?_, ?_⟩
        · intro t
          rfl
        · refine ⟨?_, ?_⟩
          · intro k
            filter_upwards [cDataEulerHatPathExt_deriv_ae_cell d N hN u k]
              with t hder
            intro ht
            calc
              PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDPath d N hN u t = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDCell d N hN u k := hder ht
              _ = (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerTau d N hN)⁻¹ • PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPivot d
                  (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
                    (u k.succ - u k.castSucc)) := rfl
          · refine ⟨?_, ?_⟩
            · intro v
              exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB_integrable d epsilon he v
            · refine ⟨cDataEulerBAtBarPath_integrable d epsilon he N hN u, ?_⟩
              refine ⟨cDataEulerBAtBarSource_eq_path d epsilon he N hN u, ?_⟩
              refine ⟨?_, ?_⟩
              · intro t
                rfl
              · refine ⟨cDataEulerPPath_integrable d N hN
                  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u), ?_⟩
                exact ⟨PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource_cell d epsilon he N hN u,
                  cDataEulerDSource_cell d N hN u,
                  PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerDStepPath_eq_deriv_ae d N hN u,
                  cDataEulerDSource_eq_deriv_ae d N hN u⟩

/-- The CData and evolution Euler operators have the same time representatives
for each fixed graph input. On one common full-measure set, their common-time
operators also agree simultaneously for every graph input. The latter
comparison is made only on the intersection of the two good-time sets. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.eulerB_toEvolutionData_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon) :
    (∀ v : d.V,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he v =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
        PParabolic.Existence.Internal.Existence.Rothe.eulerB
          (↑d : PParabolic.RotheData n p) epsilon he v) ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
      ∃ htC : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime d,
      ∃ htE : t ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime
        (↑d : PParabolic.RotheData n p),
        ∀ v : d.V,
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t htC v =
            PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime
              (↑d : PParabolic.RotheData n p)
              epsilon he t htE v) := by
  let dE : PParabolic.RotheData n p := ↑d
  refine ⟨?_, ?_⟩
  · intro v
    have hpen := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual_evolution d epsilon he v
    have hflux := PParabolic.Existence.Internal.Resolutivity.Obstacle.fluxTimeDual_toEvolutionData d v
    have hclass : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBClass d epsilon he v =
        PParabolic.Existence.Internal.Existence.Rothe.eulerBClass dE epsilon he v := by
      change PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerPenaltyTimeDual d epsilon he v + PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerFluxTimeDual d v =
        PParabolic.Existence.Internal.Existence.Rothe.eulerPenaltyTimeDual dE epsilon he v +
          PParabolic.Existence.Internal.Existence.Rothe.eulerFluxTimeDual dE v
      exact congrArg₂ (fun a b : d.XStar => a + b) hpen hflux
    exact (Lp.ext_iff).mp hclass
  · have hfieldProd : ∀ᵐ y ∂PParabolic.Existence.Rothe.productMeasure dE,
        ∀ z : PParabolic.HilbertVec n,
          PParabolic.RotheData.fullF dE y z =
            PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z := by
      change ∀ᵐ y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        ∀ z : PParabolic.HilbertVec n,
          PParabolic.RotheData.fullF dE y z =
            PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z
      exact PParabolic.Existence.Internal.Resolutivity.Obstacle.fullF_toEvolutionData_ae d
    have hfieldSections := PParabolic.Existence.Internal.Existence.Rothe.eulerSpatialSections_ae dE hfieldProd
    filter_upwards [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonTime_ae d,
      PParabolic.Existence.Internal.Existence.Rothe.eulerCommonTime_ae dE, hfieldSections]
      with t htC htE hfield
    refine ⟨htC, htE, ?_⟩
    intro v
    apply ContinuousLinearMap.ext
    intro w
    have hpoint :
        PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand dE epsilon v w t := by
      filter_upwards [hfield] with x hx
      have hflux := hx
        (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE v x)
      have hbeta := congrFun
        (congrFun (congrFun (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta_evolution d) epsilon) (x, t))
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
          d.psiExtension (x, t))
      dsimp only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand,
        PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand]
      change inner ℝ
          (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension (x, t)
            (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE v x))
          (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE w x) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon (x, t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
              d.psiExtension (x, t)) *
            PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x =
        inner ℝ
          (PParabolic.RotheData.fullF dE (x, t)
            (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE v x))
          (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE w x) +
          PParabolic.Existence.Internal.Existence.Rothe.eulerBeta dE epsilon (x, t)
            (PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x -
              d.psiExtension (x, t)) *
            PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x
      exact congrArg₂ (fun a b : ℝ => a + b)
        (congrArg (fun z : PParabolic.HilbertVec n => inner ℝ z
          (PParabolic.Existence.Internal.Existence.Rothe.gradientMap dE w x)) hflux.symm)
        (congrArg (fun b : ℝ => b *
          PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) w x) hbeta)
    calc
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime d epsilon he t htC v w =
          ∫ x, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBPairingIntegrand d epsilon v w t x
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D :=
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCommonBAtTime_apply d epsilon he t htC v w).2
      _ = ∫ x,
          PParabolic.Existence.Internal.Existence.Rothe.eulerBPairingIntegrand dE epsilon v w t x
            ∂PParabolic.FunctionSpaces.spatialMeasure d.D := integral_congr_ae hpoint
      _ = PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime dE epsilon he t htE v w :=
        (PParabolic.Existence.Internal.Existence.Rothe.eulerCommonBAtTime_apply
          dE epsilon he t htE v w).2.symm

/-- The actual source cell averages agree with the generic cell averages. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.eulerBCellAverage_toEvolutionData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) (k : Fin N) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage d epsilon he N hN u k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerBCellAverage
        (↑d : PParabolic.RotheData n p) epsilon he N hN u k := by
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBCellAverage, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_eq_eulerCellAverage]
  unfold PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage
  let dE : PParabolic.RotheData n p := ↑d
  letI : NormedAddCommGroup (StrongDual ℝ dE.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup dE
  letI : NormedSpace ℝ (StrongDual ℝ dE.V) :=
    PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace dE
  apply congrArg (fun z : StrongDual ℝ d.V =>
    (PParabolic.Existence.Internal.Existence.Rothe.eulerTau
      dE N hN)⁻¹ • z)
  have hB := (PParabolic.Existence.Internal.Resolutivity.Obstacle.eulerB_toEvolutionData_ae d epsilon he).1 (u k.succ)
  exact @integral_congr_ae ℝ (StrongDual ℝ d.V)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup dE)
    (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace dE)
    (m := inferInstance)
    (μ := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict
      (PParabolic.Existence.Internal.Existence.Rothe.eulerCell dE N hN k))
    (f := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ))
    (g := PParabolic.Existence.Internal.Existence.Rothe.eulerB dE epsilon he (u k.succ))
    (ae_mono Measure.restrict_le_self hB)

/-- The time representative along the finitely many Euler knots agrees almost
everywhere with the generic path representative. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.eulerBAtBarPath_toEvolutionData_ae {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u =ᵐ[PParabolic.FunctionSpaces.timeMeasure d.T]
      PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath
        (↑d : PParabolic.RotheData n p) epsilon he N hN u := by
  have hknots : ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ k : Fin N,
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerB d epsilon he (u k.succ) t =
        PParabolic.Existence.Internal.Existence.Rothe.eulerB
          (↑d : PParabolic.RotheData n p) epsilon he
          (u k.succ) t := by
    letI : Countable (Fin N) := inferInstance
    apply ae_all_iff.mpr
    intro k
    exact (PParabolic.Existence.Internal.Resolutivity.Obstacle.eulerB_toEvolutionData_ae d epsilon he).1 (u k.succ)
  filter_upwards [hknots] with t ht
  simp only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath,
    PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_eq_eulerCell d N hN k]
  by_cases hcell : t ∈ PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell d N hN k
  · simp [Set.indicator, hcell, ht k]
    rfl
  · simp [Set.indicator, hcell]
    rfl

/-- The source penalty averages agree with the generic averages at every time
in the source interval. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource_toEvolutionData {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (epsilon : ℝ) (he : 0 < epsilon)
    (N : ℕ) (hN : 1 ≤ N) (u : Fin (N + 1) → d.V)
    (t : Set.Ioc (0 : ℝ) d.T) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource d epsilon he N hN u t =
      PParabolic.Existence.Internal.Existence.Rothe.eulerBSource
        (↑d : PParabolic.RotheData n p) epsilon he N hN u t := by
  let dE : PParabolic.RotheData n p := ↑d
  obtain ⟨k, hcell⟩ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_cover_Ioc d N hN t
  have hcellE : t.1 ∈ PParabolic.Existence.Internal.Existence.Rothe.eulerCell dE N hN k := by
    simpa [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCell_eq_eulerCell d N hN k] using hcell
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBSource_cell d epsilon he N hN u k t hcell]
  rw [PParabolic.Existence.Internal.Existence.Rothe.eulerBSource_cell dE epsilon he N hN u k t hcellE]
  have havg : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage d N hN
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u) k =
      PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage dE N hN
        (PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath dE epsilon he N hN u) k := by
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCellAverage_eq_eulerCellAverage]
    unfold PParabolic.Existence.Internal.Existence.Rothe.eulerCellAverage
    letI : NormedAddCommGroup (StrongDual ℝ dE.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup dE
    letI : NormedSpace ℝ (StrongDual ℝ dE.V) :=
      PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace dE
    apply congrArg (fun z : StrongDual ℝ d.V =>
      (PParabolic.Existence.Internal.Existence.Rothe.eulerTau dE N hN)⁻¹ • z)
    exact @integral_congr_ae ℝ (StrongDual ℝ d.V)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedAddCommGroup dE)
      (PParabolic.Existence.Internal.Existence.Rothe.evolutionGraphDualNormedSpace dE)
      (m := inferInstance)
      (μ := (PParabolic.FunctionSpaces.timeMeasure d.T).restrict
        (PParabolic.Existence.Internal.Existence.Rothe.eulerCell dE N hN k))
      (f := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBAtBarPath d epsilon he N hN u)
      (g := PParabolic.Existence.Internal.Existence.Rothe.eulerBAtBarPath dE epsilon he N hN u)
      (ae_mono Measure.restrict_le_self
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.eulerBAtBarPath_toEvolutionData_ae d epsilon he N hN u))
  exact havg

end Wiener.Resolutivity.Obstacle

end
