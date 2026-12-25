/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.GrowthNormalization
public import PParabolic.Analysis.FiniteCellCompactness
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
public import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction
public import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
public import PParabolic.Regularity.Degenerate.ReplacementFlux.SpatialCutoff
public import PParabolic.Regularity.Degenerate.Necessity.ForcedFlux
public import PParabolic.Regularity.Degenerate.ForcedFlux.LocalGradientTransfer
public import PParabolic.Equation.Weak.Basic.Adapters
import Mathlib.Tactic
import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Necessity
open Wiener.LocalEnergy.Weak

/-- Assuming the raw forced equation `he`, energy data `hE`, and trace and flux
profiles `hm` and `hd`, testing against a fixed spatial test gives the scalar
weak identity. -/
private theorem rawProductTest_scalarWeakIdentity
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (hb : Bornology.IsBounded D)
    {U f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (he : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b T U f G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G)
    (hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
    (m d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hm : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      m t = ∫ x, U (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (hd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      d t = (∫ x, f (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ Ioo b T) :
    (∫ t, m t * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      -(∫ t, d t * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hproduct := PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation.productTest_identity hb he hE hf ψ hψ hcψ hsψ
    φ hφ hcφ hsφ
  rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := b) (T := T)
    (fun t => (∫ x, U (x,t) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) * deriv φ t)] at hproduct
  rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := b) (T := T)
    (fun t => ((∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) - ∫ x, f (x,t) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) * φ t)] at hproduct
  have hleft : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => m t * deriv φ t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t =>
        (∫ x, U (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) * deriv φ t.val) := by
    filter_upwards [hm] with t ht
    rw [ht]
  have hright : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t * φ t.val) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure b T] (fun t =>
        ((∫ x, f (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
          ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D) * φ t.val) := by
    filter_upwards [hd] with t ht
    rw [ht]
  rw [integral_congr_ae hleft, integral_congr_ae hright]
  have hsign : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      ((∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) - ∫ x, f (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) * φ t.val) =
      (fun t => -(((∫ x, f (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) * φ t.val)) := by
    funext t
    ring
  rw [hsign] at hproduct
  simpa only [integral_neg] using hproduct

private theorem scalar_path_increment_from_weak_identity
    {b T : ℝ} (hbt : b < T)
    (u : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ))
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) - u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have h := PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_integral_mul_deriv_boundary hbt u hd hweak
    (φ := fun _ : ℝ => (1:ℝ)) (by fun_prop)
  have hz : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv (fun _ : ℝ => (1:ℝ)) t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by simp
  rw [hz] at h
  simp only [mul_one] at h
  linarith

/-- Assuming the raw forced equation `he`, energy data `hE`, trace
identification `hQ`, mass profile `hm`, and integrability `hd`, the endpoint
trace fixes both endpoint masses and the cutoff test gives the scalar weak
derivative on the open interval. -/
private theorem rawProductTest_scalarEndpointIncrement
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (hbt : b < T) (hb : Bornology.IsBounded D)
    {U f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (he : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b T U f G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G)
    (hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
    (Q : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n))))
    (hQ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val))
    (m : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ))
    (hm : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      m t = ∫ x, (Q t : PParabolic.Space n → ℝ) x * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (hd : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      (∫ x, f (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    m (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) - m (PParabolic.FunctionSpaces.Evolution.initialTime hbt) =
      ∫ t, (∫ x, f (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  have hmU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      m (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) =
        ∫ x, U (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hQ] with t hQt
    rw [hm]
    have hproduct : (fun x => (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) x * ψ x) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] (fun x => U (x,t.val) * ψ x) := by
      filter_upwards [hQt] with x hx
      rw [hx]
    exact integral_congr_ae hproduct
  let d : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun t =>
    (∫ x, f (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D
  have hflux : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      d t = (∫ x, f (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D := Eventually.of_forall fun _ => rfl
  have hweak : ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
        m (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    intro φ hφ hcφ hsφ
    exact rawProductTest_scalarWeakIdentity hb he hE hf ψ hψ hcψ hsψ
      (fun t => m (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) d hmU hflux (φ := φ) hφ hcφ hsφ
  have hd' : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hd
  have hinc := scalar_path_increment_from_weak_identity hbt m hd' hweak
  simpa only [d] using hinc
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution LocalEnergy.Weak

/-- Raw energy and the bounded-domain forcing class make the scalar
source-minus-flux pairing integrable for every smooth compact spatial test. -/
private theorem raw_cutoff_drift_integrable
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (hb : Bornology.IsBounded D)
    {U f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G)
    (hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      (∫ x, f (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hψtop : MemLp ψ ∞ (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D
  have hft := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hf
  have hGt := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hE.gradient_memLp
  have hsrc : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val) * ψ y.1)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have h := (hft.integrable p.dual.q_one_lt.le).smul_of_top_right
      (hψtop.comp_fst (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    apply h.congr
    filter_upwards [] with y
    change ψ y.1 * f (y.1,y.2.val) = f (y.1,y.2.val) * ψ y.1
    ring
  have hgrad : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.smoothSpatialGradient ψ y.1)
      p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).comp_fst (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  have hflux : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ y.1))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hGt) hgrad
  exact hsrc.integral_prod_right.sub hflux.integral_prod_right
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- Integrating a bounded compactly supported spatial test against the actual
L1 class is continuous in that class, on every source domain. -/
private theorem continuous_l1_spatial_pairing {n : ℕ} (D : Set (PParabolic.Space n))
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ) :
    Continuous (fun v : Lp ℝ 1 (volume : Measure (PParabolic.Space n)) => ∫ x in D, v x * ψ x) := by
  let E := Lp ℝ 1 (volume : Measure (PParabolic.Space n))
  obtain ⟨K,hK⟩ := hcψ.exists_bound_of_continuous hψ.continuous
  have hK0 : 0 ≤ K := (norm_nonneg (ψ 0)).trans (hK 0)
  have hψtop : MemLp ψ ∞ (volume : Measure (PParabolic.Space n)) :=
    hψ.continuous.memLp_of_hasCompactSupport hcψ
  have hint (v : E) : Integrable (fun x => v x * ψ x) (volume : Measure (PParabolic.Space n)) := by
    have h := (L1.integrable_coeFn v).smul_of_top_right hψtop
    apply h.congr
    filter_upwards [] with x
    change ψ x * v x = v x * ψ x
    ring
  let F : E → ℝ := fun v => ∫ x in D, v x * ψ x
  have hdiff (v w : E) : F v-F w = ∫ x in D, (v-w) x * ψ x := by
    change (∫ x in D, v x * ψ x) - (∫ x in D, w x * ψ x) = _
    rw [← integral_sub (hint v).integrableOn (hint w).integrableOn]
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self (Lp.coeFn_sub v w)] with x hx
    change v x * ψ x-w x * ψ x = (v-w) x * ψ x
    simp only [Pi.sub_apply] at hx
    rw [hx]
    ring
  have hbound (v w : E) : |F v-F w| ≤ K * ‖v-w‖ := by
    rw [hdiff]
    let z := v-w
    have hg : Integrable (fun x => z x * ψ x) (volume : Measure (PParabolic.Space n)) := hint z
    have hdom : Integrable (fun x => K * ‖z x‖) (volume : Measure (PParabolic.Space n)) :=
      (L1.integrable_coeFn z).norm.const_mul K
    have hpoint : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), ‖z x * ψ x‖ ≤ K * ‖z x‖ := by
      filter_upwards [] with x
      rw [norm_mul]
      nlinarith [hK x, norm_nonneg (z x)]
    calc
      |∫ x in D, z x * ψ x| ≤ ∫ x in D, ‖z x * ψ x‖ := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := (volume : Measure (PParabolic.Space n)).restrict D)
            (fun x => z x * ψ x))
      _ ≤ ∫ x in D, K * ‖z x‖ :=
        integral_mono_ae hg.norm.integrableOn hdom.integrableOn
          (ae_mono Measure.restrict_le_self hpoint)
      _ ≤ ∫ x, K * ‖z x‖ :=
        setIntegral_le_integral hdom (Eventually.of_forall fun x => mul_nonneg hK0 (norm_nonneg _))
      _ = K * ‖z‖ := by rw [integral_const_mul, L1.norm_eq_integral_norm]
  have hLip : LipschitzWith ⟨K,hK0⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq, dist_eq_norm]
    exact hbound v w
  exact hLip.continuous
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution LocalEnergy.Weak

/-- Testing the original raw forced equation by a fixed smooth spatial test
integrates to the actual source L1 traces at both endpoints. The scalar
pairing and its integrability are constructed from the original data. -/
private theorem raw_forced_cutoff_endpoint_identity
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (hbt : b < T) (hb : Bornology.IsBounded D)
    {U f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (he : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b T U f G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G)
    (hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
    (Q : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n))))
    (hQ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val)) :
    (∫ x in D, (Q (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) : PParabolic.Space n → ℝ) x * ψ x) -
      (∫ x in D, (Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.Space n → ℝ) x * ψ x) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, (∫ x, f (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let m : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) := ⟨fun t => ∫ x in D, Q t x * ψ x,
    (continuous_l1_spatial_pairing D ψ hψ hcψ).comp Q.continuous⟩
  have hm : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      m t = ∫ x, (Q t : PParabolic.Space n → ℝ) x * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D := fun _ => rfl
  have hd := raw_cutoff_drift_integrable hb hE hf ψ hψ hcψ
  have h := rawProductTest_scalarEndpointIncrement hbt hb he hE hf ψ hψ hcψ hsψ Q hQ m hm hd
  exact h
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution LocalEnergy.Weak

/-- The original forced equation and its actual nonnegative L1 traces give the
source cutoff mass inequality, with a universal C/R gradient factor. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.exists_raw_forced_cutoff_mass_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (p : PParabolic.Exponent) (R : ℝ) (_hR : 0 < R)
      (b T : ℝ) (_hbt : b < T),
    let D := PParabolic.euclideanBall (n := n) (2*R)
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b T U f G →
      MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ f y) →
      ∀ (Q : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ t, ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Q t x) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val)) →
      ∃ η : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ D ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall (n := n) R, η x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ C/R) ∧
        (∫ x in PParabolic.euclideanBall (n := n) R, (Q (PParabolic.FunctionSpaces.Evolution.terminalTime _hbt) : PParabolic.Space n → ℝ) x) ≤
          (∫ x in D, (Q (PParabolic.FunctionSpaces.Evolution.initialTime _hbt) : PParabolic.Space n → ℝ) x) +
          (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) +
          C/R * ∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
  obtain ⟨K,hK,Hcut⟩ := PParabolic.Regularity.Internal.Necessity.exists_flux_spatial_cutoff_constant
  refine ⟨2*K, by linarith, ?_⟩
  intro n p R hR b T hbt
  dsimp only
  intro U f G hE he hf hf0 Q hQ0 hQ
  let D := PParabolic.euclideanBall (n := n) (2*R)
  let B := PParabolic.euclideanBall (n := n) R
  have hhalf : 0 < R/2 := by linarith
  obtain ⟨η,hη,hηc,hηs,hη01,hηone,hηg⟩ := Hcut n (R/2) hhalf
  have hs : tsupport η ⊆ D := by
    intro x hx
    have h := hηs hx
    change PParabolic.spatialLength x < 3*(R/2) at h
    change PParabolic.spatialLength x < 2*R
    linarith
  have hone : ∀ x ∈ B, η x = 1 := by
    intro x hx
    apply hηone x
    change PParabolic.spatialLength x < 2*(R/2)
    change PParabolic.spatialLength x < R at hx
    linarith
  have hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ (2*K)/R := by
    intro x
    have heq : K/(R/2) = (2*K)/R := by field_simp
    simpa only [heq] using hηg x
  have hBD : B ⊆ D := by
    intro x hx
    change PParabolic.spatialLength x < R at hx
    change PParabolic.spatialLength x < 2*R
    linarith
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) (2*R)).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hηtop : MemLp η ∞ (volume : Measure (PParabolic.Space n)) :=
    hη.continuous.memLp_of_hasCompactSupport hηc
  have hQprod (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      Integrable (fun x => Q t x * η x) (volume : Measure (PParabolic.Space n)) := by
    have h := (L1.integrable_coeFn (Q t)).smul_of_top_right hηtop
    apply h.congr
    filter_upwards [] with x
    change η x * Q t x = Q t x * η x
    ring
  have hterm : (∫ x in B, (Q (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) : PParabolic.Space n → ℝ) x) ≤
      ∫ x in D, (Q (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) : PParabolic.Space n → ℝ) x * η x := by
    have heq : (∫ x in B, (Q (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) : PParabolic.Space n → ℝ) x) =
        ∫ x in B, (Q (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) : PParabolic.Space n → ℝ) x * η x := by
      apply setIntegral_congr_fun (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).measurableSet
      intro x hx
      change (Q (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) : PParabolic.Space n → ℝ) x = Q (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x * η x
      rw [hone x hx, mul_one]
    rw [heq]
    apply integral_mono_measure (Measure.restrict_mono hBD le_rfl) ?_
      (hQprod (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)).integrableOn
    filter_upwards [ae_mono Measure.restrict_le_self (hQ0 (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))] with x hx
    exact mul_nonneg hx (hη01 x).1
  have hinit : (∫ x in D, (Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.Space n → ℝ) x * η x) ≤
      ∫ x in D, (Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.Space n → ℝ) x := by
    apply integral_mono_ae (hQprod (PParabolic.FunctionSpaces.Evolution.initialTime hbt)).integrableOn
      (L1.integrable_coeFn (Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt))).integrableOn
    filter_upwards [ae_mono Measure.restrict_le_self (hQ0 (PParabolic.FunctionSpaces.Evolution.initialTime hbt))] with x hx
    exact mul_le_of_le_one_right hx (hη01 x).2
  have hft := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hf
  have hGt := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hE.gradient_memLp
  have hfint : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := hft.integrable p.dual.q_one_lt.le
  have hηtopD : MemLp η ∞ (PParabolic.FunctionSpaces.spatialMeasure D) := hηtop.restrict D
  have hsrc : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (y.1,y.2.val) * η y.1)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have h := hfint.smul_of_top_right (hηtopD.comp_fst (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    apply h.congr
    filter_upwards [] with y
    change η y.1 * f (y.1,y.2.val) = f (y.1,y.2.val) * η y.1
    ring
  have hgradLp : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.smoothSpatialGradient η y.1)
      p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hη hηc).comp_fst (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  have hflux : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient η y.1))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hGt) hgradLp
  have hmag : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ‖G (y.1,y.2.val)‖^(p.val-1))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have h := ((PParabolic.Equation.Internal.memLp_pFlux p hGt).integrable p.dual.q_one_lt.le).norm
    apply h.congr
    filter_upwards [] with y
    exact PParabolic.Equation.Internal.norm_pFlux p _
  have hsrcBound : (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, f (y.1,y.2.val) * η y.1
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, f (y.1,y.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    apply integral_mono_ae hsrc hfint
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hf0] with y hy
    exact mul_le_of_le_one_right hy (hη01 y.1).2
  have hC0 : 0 ≤ (2*K)/R := div_nonneg (by linarith) hR.le
  have hfluxBound : -(∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient η y.1)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤
      (2*K)/R * ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, ‖G (y.1,y.2.val)‖^(p.val-1)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    have hpoint : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
        -inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient η y.1) ≤
          (2*K)/R * ‖G (y.1,y.2.val)‖^(p.val-1) := by
      filter_upwards [] with y
      have hnorm : ‖inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient η y.1)‖ ≤
          ‖PParabolic.Equation.pFlux p (G (y.1,y.2.val))‖ * ‖PParabolic.FunctionSpaces.smoothSpatialGradient η y.1‖ :=
        norm_inner_le_norm _ _
      have habs : -inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient η y.1) ≤
          ‖inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient η y.1)‖ := by
        rw [Real.norm_eq_abs]
        exact neg_le_abs _
      rw [PParabolic.Equation.Internal.norm_pFlux] at hnorm
      have hpow0 : 0 ≤ ‖G (y.1,y.2.val)‖^(p.val-1) := Real.rpow_nonneg (norm_nonneg _) _
      have hprod := mul_le_mul_of_nonneg_left (hgrad y.1) hpow0
      exact habs.trans (hnorm.trans (by nlinarith [hprod]))
    have h := integral_mono_ae hflux.neg (hmag.const_mul ((2*K)/R)) hpoint
    simpa only [Pi.neg_apply, integral_neg, integral_const_mul] using h
  have hid := Wiener.Necessity.raw_forced_cutoff_endpoint_identity hbt
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) (2*R)) he hE hf η hη hηc hs Q hQ
  rw [integral_sub hsrc.integral_prod_right hflux.integral_prod_right,
    ← integral_prod_symm _ hsrc, ← integral_prod_symm _ hflux] at hid
  change (∫ x in D, (Q (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) : PParabolic.Space n → ℝ) x * η x) -
      (∫ x in D, (Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.Space n → ℝ) x * η x) =
    (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, f (y.1,y.2.val) * η y.1 ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) -
      ∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
        inner ℝ (PParabolic.Equation.pFlux p (G (y.1,y.2.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient η y.1)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T at hid
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T f] at hsrcBound
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T (fun y => ‖G y‖^(p.val-1))] at hfluxBound
  refine ⟨η,hη,hηc,hs,hη01,hone,hgrad,?_⟩
  change (∫ x in B, (Q (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) : PParabolic.Space n → ℝ) x) ≤
    (∫ x in D, (Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.Space n → ℝ) x) +
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) +
        (2*K)/R * ∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  linarith only [hterm,hinit,hid,hsrcBound,hfluxBound]
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity

private theorem abs_setIntegral_l1_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (v : Lp ℝ 1 μ) (D : Set α) :
    |∫ x in D, v x ∂μ| ≤ ‖v‖ := by
  have hi : Integrable (fun x => |v x|) μ := (L1.integrable_coeFn v).abs
  calc
    |∫ x in D, v x ∂μ| ≤ ∫ x in D, |v x| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ.restrict D) (fun x => v x))
    _ ≤ ∫ x, |v x| ∂μ :=
      setIntegral_le_integral hi (Eventually.of_forall fun x => abs_nonneg (v x))
    _ = ‖v‖ := by rw [L1.norm_eq_integral_norm]; simp only [Real.norm_eq_abs]

private theorem setIntegral_l1_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (v w : Lp ℝ 1 μ) (D : Set α) :
    (∫ x in D, (v-w) x ∂μ) = (∫ x in D, v x ∂μ) - ∫ x in D, w x ∂μ := by
  have hsub : (fun x => (v-w) x) =ᵐ[μ.restrict D] (fun x => v x-w x) := by
    filter_upwards [ae_mono Measure.restrict_le_self (Lp.coeFn_sub v w)] with x hx
    exact hx
  rw [integral_congr_ae hsub]
  exact integral_sub (L1.integrable_coeFn v).integrableOn (L1.integrable_coeFn w).integrableOn

/-- Restricting the source radius supremum to radii at least rho makes it
finite and Lipschitz in the original L1 trace. -/
private theorem truncated_growth_norm_L1_continuous
    {n : ℕ} {b T : ℝ} (ν ρ : ℝ) (hν : 0 ≤ ν) (hρ : 0 < ρ)
    (Q : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n)))) :
    let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
      Set.range (fun r : {r : ℝ // ρ ≤ r} =>
        r.val ^ (-ν) * ∫ x in PParabolic.euclideanBall (n := n) r.val, v x)
    (∀ t, BddAbove (A (Q t))) ∧
    (∀ t s, |sSup (A (Q t)) - sSup (A (Q s))| ≤ ρ ^ (-ν) * ‖Q t-Q s‖) ∧
    Continuous (fun t => sSup (A (Q t))) := by
  classical
  let E := Lp ℝ 1 (volume : Measure (PParabolic.Space n))
  let R := {r : ℝ // ρ ≤ r}
  let : Nonempty R := ⟨⟨ρ, le_rfl⟩⟩
  let C : ℝ := ρ ^ (-ν)
  have hC : 0 ≤ C := Real.rpow_nonneg hρ.le _
  let F : E → R → ℝ := fun v r =>
    r.val ^ (-ν) * ∫ x in PParabolic.euclideanBall (n := n) r.val, v x
  let A : E → Set ℝ := fun v => Set.range (F v)
  let N : E → ℝ := fun v => sSup (A v)
  have hpow (r : R) : 0 ≤ r.val ^ (-ν) ∧ r.val ^ (-ν) ≤ C := by
    refine ⟨Real.rpow_nonneg (hρ.le.trans r.property) _, ?_⟩
    exact Real.rpow_le_rpow_of_nonpos hρ r.property (neg_nonpos.mpr hν)
  have hFbound (v : E) (r : R) : |F v r| ≤ C * ‖v‖ := by
    have hm := abs_setIntegral_l1_le v (PParabolic.euclideanBall (n := n) r.val)
    change |r.val ^ (-ν) * (∫ x in PParabolic.euclideanBall (n := n) r.val, v x)| ≤ C * ‖v‖
    rw [abs_mul, abs_of_nonneg (hpow r).1]
    exact (mul_le_mul_of_nonneg_left hm (hpow r).1).trans
      (mul_le_mul_of_nonneg_right (hpow r).2 (norm_nonneg v))
  have hBdd (v : E) : BddAbove (A v) := by
    refine ⟨C * ‖v‖, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact (le_abs_self (F v r)).trans (hFbound v r)
  have hFdiff (v w : E) (r : R) : |F v r-F w r| ≤ C * ‖v-w‖ := by
    have hm := abs_setIntegral_l1_le (v-w) (PParabolic.euclideanBall (n := n) r.val)
    rw [setIntegral_l1_sub] at hm
    change |r.val ^ (-ν) * (∫ x in PParabolic.euclideanBall (n := n) r.val, v x) -
      r.val ^ (-ν) * (∫ x in PParabolic.euclideanBall (n := n) r.val, w x)| ≤ C * ‖v-w‖
    rw [← mul_sub, abs_mul, abs_of_nonneg (hpow r).1]
    exact (mul_le_mul_of_nonneg_left hm (hpow r).1).trans
      (mul_le_mul_of_nonneg_right (hpow r).2 (norm_nonneg (v-w)))
  have hNle (v w : E) : N v ≤ N w + C * ‖v-w‖ := by
    apply csSup_le (Set.range_nonempty (F v))
    rintro _ ⟨r, rfl⟩
    have h := (abs_le.mp (hFdiff v w r)).2
    have hs : F w r ≤ N w := le_csSup (hBdd w) ⟨r, rfl⟩
    linarith
  have hNdiff (v w : E) : |N v-N w| ≤ C * ‖v-w‖ := by
    have h1 := hNle v w
    have h2 := hNle w v
    rw [norm_sub_rev] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hLip : LipschitzWith ⟨C, hC⟩ N := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq, dist_eq_norm]
    exact hNdiff v w
  change (∀ t, BddAbove (A (Q t))) ∧
    (∀ t s, |N (Q t)-N (Q s)| ≤ C * ‖Q t-Q s‖) ∧
      Continuous (fun t => N (Q t))
  exact ⟨fun t => hBdd (Q t), fun t s => hNdiff (Q t) (Q s),
    hLip.continuous.comp Q.continuous⟩
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Necessity
open Evolution

/-- The running maximum on the actual closed source interval is attained and
continuous whenever the original time profile is continuous. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.continuous_running_max {b T : ℝ} (hbt : b < T)
    (N : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)) :
    let A := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => N '' {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | s.val ≤ t.val}
    (∀ t, ∃ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val ∧ sSup (A t) = N s) ∧
      Continuous (fun t => sSup (A t)) := by
  classical
  let I : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → Set (PParabolic.FunctionSpaces.Evolution.ClosedTime b T) := fun t => {s | s.val ≤ t.val}
  let A : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → Set ℝ := fun t => N '' I t
  let M : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → ℝ := fun t => sSup (A t)
  have hIc (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : IsCompact (I t) := by
    apply isCompact_univ.of_isClosed_subset
    · exact isClosed_le continuous_subtype_val continuous_const
    · exact subset_univ _
  have hIne (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : (I t).Nonempty :=
    ⟨PParabolic.FunctionSpaces.Evolution.initialTime hbt, t.property.1⟩
  have hAc (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : IsCompact (A t) := (hIc t).image N.continuous
  have hAne (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : (A t).Nonempty := (hIne t).image N
  have hAb (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : BddAbove (A t) := (hAc t).bddAbove
  have hMmember (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T} (hs : s.val ≤ t.val) :
      N s ≤ M t := le_csSup (hAb t) ⟨s,hs,rfl⟩
  have hAttain (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      ∃ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val ∧ M t = N s := by
    obtain ⟨s,hs,hmax⟩ := (hIc t).exists_isMaxOn (hIne t) N.continuous.continuousOn
    refine ⟨s,hs,le_antisymm ?_ (hMmember t hs)⟩
    apply csSup_le (hAne t)
    rintro _ ⟨a,ha,rfl⟩
    exact hmax ha
  have hCont : Continuous M := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,huniform⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous N.continuous) (ε/2) (half_pos hε)
    refine ⟨δ,hδ,?_⟩
    intro x hx
    have hle (x y : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hxy : dist x y < δ) :
        M x ≤ M y + ε/2 := by
      apply csSup_le (hAne x)
      rintro _ ⟨a,ha,rfl⟩
      let a' : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨min a.val y.val,
        le_min a.property.1 y.property.1, (min_le_left _ _).trans a.property.2⟩
      have ha'y : a'.val ≤ y.val := min_le_right _ _
      have hdist : dist a a' ≤ dist x y := by
        change |a.val-min a.val y.val| ≤ |x.val-y.val|
        by_cases hay : a.val ≤ y.val
        · simp only [min_eq_left hay, sub_self, abs_zero, abs_nonneg]
        · have hya : y.val ≤ a.val := le_of_not_ge hay
          rw [min_eq_right hya, abs_of_nonneg (sub_nonneg.mpr hya)]
          exact (sub_le_sub_right ha y.val).trans (le_abs_self _)
      have hN := huniform (hdist.trans_lt hxy)
      rw [Real.dist_eq] at hN
      have hNle : N a ≤ N a' + ε/2 := by
        have h := (abs_lt.mp hN).2
        linarith
      have hmy := hMmember y ha'y
      linarith
    have h1 := hle x t hx
    have h2 := hle t x (by simpa only [dist_comm] using hx)
    rw [Real.dist_eq]
    have habs : |M x-M t| ≤ ε/2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact habs.trans_lt (half_lt_self hε)
  change (∀ t, ∃ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val ∧ M t = N s) ∧ Continuous M
  exact ⟨hAttain,hCont⟩
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution

/-- The restricted source growth supremum and its running maximum are finite
and continuous on the original closed time interval. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.restricted_growth_trace_properties
    {n : ℕ} {b T : ℝ} (hbt : b < T) (p ρ : ℝ) (hp : 2 < p) (hρ : 0 < ρ)
    (Q : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n)))) :
    let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
      Set.range (fun r : {r : ℝ // ρ ≤ r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall (n := n) r.val, v x)
    let N := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => sSup (A (Q t))
    let M := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => sSup (N '' {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | s.val ≤ t.val})
    (∀ t, BddAbove (A (Q t))) ∧
    (∀ t s, |N t-N s| ≤ ρ ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ‖Q t-Q s‖) ∧
    Continuous N ∧
    (∀ t, ∃ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val ∧ M t = N s) ∧ Continuous M := by
  have hν : 0 ≤ PParabolic.Capacity.Internal.Necessity.growthNu n p := by
    rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p hp).1]
    positivity
  have hN := Wiener.Necessity.truncated_growth_norm_L1_continuous (PParabolic.Capacity.Internal.Necessity.growthNu n p) ρ hν hρ Q
  dsimp only at hN ⊢
  let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
    Set.range (fun r : {r : ℝ // ρ ≤ r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall (n := n) r.val, v x)
  let N : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) := ⟨fun t => sSup (A (Q t)), hN.2.2⟩
  have hM := PParabolic.Boundary.Internal.Necessity.continuous_running_max hbt N
  change (∀ t, BddAbove (A (Q t))) ∧
    (∀ t s, |N t-N s| ≤ ρ ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ‖Q t-Q s‖) ∧
    Continuous N ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∃ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val ∧
      sSup (N '' {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | s.val ≤ t.val}) = N s) ∧
    Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => sSup (N '' {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | s.val ≤ t.val}))
  exact ⟨hN.1,hN.2.1,N.continuous,hM.1,hM.2⟩
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution LocalEnergy.Weak

private theorem mass_le_weighted_sup (ν : ℝ) (m : ℝ → ℝ)
    (hB : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} => r.val^(-ν)*m r.val)))
    (r : ℝ) (hr : 0 < r) :
    m r ≤ r^ν * sSup (Set.range (fun r : {r : ℝ // 0 < r} => r.val^(-ν)*m r.val)) := by
  have hv : r^(-ν)*m r ≤ sSup (Set.range (fun r : {r : ℝ // 0 < r} => r.val^(-ν)*m r.val)) :=
    le_csSup hB ⟨⟨r,hr⟩,rfl⟩
  have hc : r^ν * r^(-ν) = 1 := by
    rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  have hh := mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg hr.le ν)
  rwa [← mul_assoc, hc, one_mul] at hh

/-- The two non-flux terms in the source cutoff estimate are controlled by
the literal initial and forcing growth suprema. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.growth_initial_and_source_terms
    {n : ℕ} (p : ℝ) (b T t R : ℝ) (htT : t ≤ T) (hR : 0 < R)
    (q₀ : Lp ℝ 1 (volume : Measure (PParabolic.Space n)))
    (hq₀ : ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ q₀ x)
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T))
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T, 0 ≤ f y)
    (hN : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall (n := n) r.val, q₀ x)))
    (hF : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))) :
    let N := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall (n := n) r.val, q₀ x))
    let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
    0 ≤ N ∧ 0 ≤ F ∧
    (∫ x in PParabolic.euclideanBall (n := n) (2*R), q₀ x) ≤
      (2:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p)*R^(PParabolic.Capacity.Internal.Necessity.growthNu n p)*N ∧
    (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t) ≤
      (2:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p)*R^(PParabolic.Capacity.Internal.Necessity.growthNu n p)*F ∧
    (∫ x in PParabolic.euclideanBall (n := n) (2*R), q₀ x) +
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t) ≤
        (2:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p)*R^(PParabolic.Capacity.Internal.Necessity.growthNu n p)*(N+F) := by
  let ν := PParabolic.Capacity.Internal.Necessity.growthNu n p
  let N := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν) * ∫ x in PParabolic.euclideanBall (n := n) r.val, q₀ x))
  let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
  have h2R : 0 < 2*R := by positivity
  have hN0 : 0 ≤ N := by
    have hmass : 0 ≤ ∫ x in PParabolic.euclideanBall (n := n) 1, q₀ x :=
      integral_nonneg_of_ae (ae_mono Measure.restrict_le_self hq₀)
    have hle := le_csSup hN ⟨⟨1,by norm_num⟩,rfl⟩
    have hle' : (∫ x in PParabolic.euclideanBall (n := n) 1, q₀ x) ≤ N := by
      simpa only [N,ν,Real.one_rpow,one_mul] using hle
    exact hmass.trans hle' 
  have hF0 : 0 ≤ F := by
    have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 1) b T ≤
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T :=
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) (Subset.refl _)
    have hmass : 0 ≤ ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 1) b T :=
      integral_nonneg_of_ae (ae_mono hm hf0)
    have hle := le_csSup hF ⟨⟨1,by norm_num⟩,rfl⟩
    have hle' : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 1) b T) ≤ F := by
      simpa only [F,ν,Real.one_rpow,one_mul] using hle
    exact hmass.trans hle' 
  have hNmass : (∫ x in PParabolic.euclideanBall (n := n) (2*R), q₀ x) ≤ (2*R)^ν*N := by
    exact Wiener.Necessity.mass_le_weighted_sup ν (fun r => ∫ x in PParabolic.euclideanBall (n := n) r, q₀ x) hN (2*R) h2R
  have hFmass : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (2*R)) b T) ≤
      (2*R)^ν*F := by
    exact Wiener.Necessity.mass_le_weighted_sup ν (fun r => ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) b T) hF (2*R) h2R
  have hspace : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (2*R)) b T ≤
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) (Subset.refl _)
  have htime : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (2*R)) b t ≤
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (2*R)) b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.refl _) (fun _ hs => ⟨hs.1,hs.2.trans_le htT⟩)
  have hshort : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (2*R)) b t) ≤
      ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (2*R)) b T :=
    integral_mono_measure htime (ae_mono hspace hf0) (hf.mono_measure hspace)
  have hpow : (2*R)^ν = (2:ℝ)^ν * R^ν := Real.mul_rpow (by norm_num) hR.le
  rw [hpow] at hNmass hFmass
  have hFshort := hshort.trans hFmass
  change 0 ≤ N ∧ 0 ≤ F ∧
    (∫ x in PParabolic.euclideanBall (n := n) (2*R), q₀ x) ≤ (2:ℝ)^ν*R^ν*N ∧
    (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t) ≤ (2:ℝ)^ν*R^ν*F ∧
    (∫ x in PParabolic.euclideanBall (n := n) (2*R), q₀ x) +
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t) ≤
        (2:ℝ)^ν*R^ν*(N+F)
  refine ⟨hN0,hF0,hNmass,hFshort,?_⟩
  linarith only [hNmass,hFshort]
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution LocalEnergy.Weak

/-- The forced-flux budget on the original B(4R) and time interval is bounded
by the literal restricted running maximum and full-interval forcing growth. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.growth_source_budget_bound
    {n : ℕ} {b T : ℝ} (hbt : b < T) (p ρ : ℝ) (hp : 2 < p) (hρ : 0 < ρ)
    (Q : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n))))
    (hQ0 : ∀ t, ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Q t x)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hQ : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val))
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T))
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T, 0 ≤ f y)
    (hF : BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T)))
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hbt' : b < t.val) (R : ℝ) (hρR : ρ ≤ R) :
    let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
      Set.range (fun r : {r : ℝ // ρ ≤ r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall (n := n) r.val, v x)
    let N := fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => sSup (A (Q s))
    let M := sSup (N '' {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | s.val ≤ t.val})
    let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
    let S := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b t.val => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R)))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val) + ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b t.val
    0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ S ∧
      S ≤ (4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p)*R^(PParabolic.Capacity.Internal.Necessity.growthNu n p)*(M+F) := by
  classical
  let ν := PParabolic.Capacity.Internal.Necessity.growthNu n p
  let D := PParabolic.euclideanBall (n := n) (4*R)
  let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
    Set.range (fun r : {r : ℝ // ρ ≤ r} =>
      r.val^(-ν) * ∫ x in PParabolic.euclideanBall (n := n) r.val, v x)
  let N : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → ℝ := fun s => sSup (A (Q s))
  let I : Set (PParabolic.FunctionSpaces.Evolution.ClosedTime b T) := {s | s.val ≤ t.val}
  let M := sSup (N '' I)
  let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
  let mass : PParabolic.FunctionSpaces.Evolution.Time b t.val → ℝ := fun s => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure D
  let S := essSup mass (PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val) + ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t.val
  have hR : 0 < R := hρ.trans_le hρR
  have h4R : 0 < 4*R := by positivity
  have hρ4R : ρ ≤ 4*R := by linarith
  have hν : 0 ≤ ν := by dsimp [ν]; rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p hp).1]; positivity
  have htrace := PParabolic.Boundary.Internal.Necessity.restricted_growth_trace_properties hbt p ρ hp hρ Q
  have hNbound : ∀ s, BddAbove (A (Q s)) := htrace.1
  have hNcont : Continuous N := htrace.2.2.1
  have hIc : IsCompact I := by
    apply isCompact_univ.of_isClosed_subset
    · exact isClosed_le continuous_subtype_val continuous_const
    · exact subset_univ _
  have hMbdd : BddAbove (N '' I) := (hIc.image hNcont).bddAbove
  have hN0 (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : 0 ≤ N s := by
    have hmass : 0 ≤ ∫ x in PParabolic.euclideanBall (n := n) ρ, (Q s : PParabolic.Space n → ℝ) x :=
      integral_nonneg_of_ae (ae_mono Measure.restrict_le_self (hQ0 s))
    have hv : 0 ≤ ρ^(-ν) * (∫ x in PParabolic.euclideanBall (n := n) ρ, (Q s : PParabolic.Space n → ℝ) x) :=
      mul_nonneg (Real.rpow_nonneg hρ.le _) hmass
    exact hv.trans (le_csSup (hNbound s) ⟨⟨ρ,le_rfl⟩,rfl⟩)
  have htI : t ∈ I := by change t.val ≤ t.val; exact le_rfl
  have hM0 : 0 ≤ M := (hN0 t).trans (le_csSup hMbdd ⟨t,htI,rfl⟩)
  have hF0 : 0 ≤ F := by
    have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 1) b T ≤
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T :=
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) (Subset.refl _)
    have hmass : 0 ≤ ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 1) b T :=
      integral_nonneg_of_ae (ae_mono hm hf0)
    have hle := le_csSup hF ⟨⟨1,by norm_num⟩,rfl⟩
    have hle' : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) 1) b T) ≤ F := by
      simpa only [F,ν,Real.one_rpow,one_mul] using hle
    exact hmass.trans hle'
  have hQmass (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      (∫ x in D, (Q s : PParabolic.Space n → ℝ) x) ≤ (4*R)^ν*N s := by
    have hv : (4*R)^(-ν)*(∫ x in D, (Q s : PParabolic.Space n → ℝ) x) ≤ N s :=
      le_csSup (hNbound s) ⟨⟨4*R,hρ4R⟩,rfl⟩
    have hc : (4*R)^ν*(4*R)^(-ν) = 1 := by
      rw [← Real.rpow_add h4R, add_neg_cancel, Real.rpow_zero]
    have hh := mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg h4R.le ν)
    rwa [← mul_assoc,hc,one_mul] at hh
  have hQshort : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val,
      (Q ⟨s.val,s.property.1.le,s.property.2.le.trans t.property.2⟩ : PParabolic.Space n → ℝ)
        =ᵐ[volume] fun x => U (x,s.val) := by
    filter_upwards [(PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion
      (show b ≤ b from le_rfl) t.property.2).ae hQ] with s hs
    exact hs
  have hmassRange : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val, 0 ≤ mass s ∧ mass s ≤ (4*R)^ν*M := by
    filter_upwards [hQshort] with s hsQ
    let s' : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨s.val,s.property.1.le,s.property.2.le.trans t.property.2⟩
    have hs' : s'.val ≤ t.val := s.property.2.le
    have heq : mass s = ∫ x in D, (Q s' : PParabolic.Space n → ℝ) x := by
      apply integral_congr_ae
      filter_upwards [ae_mono Measure.restrict_le_self hsQ] with x hx
      exact hx.symm
    have hm0 : 0 ≤ ∫ x in D, (Q s' : PParabolic.Space n → ℝ) x :=
      integral_nonneg_of_ae (ae_mono Measure.restrict_le_self (hQ0 s'))
    have hNM : N s' ≤ M := le_csSup hMbdd ⟨s',hs',rfl⟩
    rw [heq]
    exact ⟨hm0,(hQmass s').trans
      (mul_le_mul_of_nonneg_left hNM (Real.rpow_nonneg h4R.le ν))⟩
  let : NeZero (PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val) := ⟨by
    intro hz
    have hh : PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val univ = 0 := by rw [hz]; rfl
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ,Real.volume_Ioo] at hh
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hbt')).ne' hh⟩
  have hupper : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val, mass s ≤ (4*R)^ν*M :=
    hmassRange.mono fun _ h => h.2
  have hlower : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val, 0 ≤ mass s :=
    hmassRange.mono fun _ h => h.1
  have hbd : IsBoundedUnder (· ≤ ·) (ae (PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val)) mass := ⟨_,hupper⟩
  have hco : IsCoboundedUnder (· ≤ ·) (ae (PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val)) mass := by
    refine ⟨0,?_⟩
    intro a ha
    have ha' : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val, mass s ≤ a := Filter.eventually_map.mp ha
    obtain ⟨s,hs0,hs⟩ := (hlower.and ha').exists
    exact hs0.trans hs
  have hess : essSup mass (PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val) ≤ (4*R)^ν*M :=
    essSup_le_of_ae_le _ hupper hco
  have hess0 : 0 ≤ essSup mass (PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val) := by
    have hae := ae_le_essSup hbd
    obtain ⟨s,hs0,hs⟩ := (hlower.and hae).exists
    exact hs0.trans hs
  have hspace : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) (Subset.refl _)
  have htime : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t.val ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.refl _) (fun _ hs => ⟨hs.1,hs.2.trans_le t.property.2⟩)
  have hfshort0 : 0 ≤ ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t.val :=
    integral_nonneg_of_ae (ae_mono (htime.trans hspace) hf0)
  have hfshort : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t.val) ≤
      ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
    integral_mono_measure htime (ae_mono hspace hf0) (hf.mono_measure hspace)
  have hFmass : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ (4*R)^ν*F :=
    Wiener.Necessity.mass_le_weighted_sup ν (fun r => ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) b T) hF (4*R) h4R
  have hpow : (4*R)^ν = (4:ℝ)^ν*R^ν := Real.mul_rpow (by norm_num) hR.le
  have hS0 : 0 ≤ S := add_nonneg hess0 hfshort0
  have hSbound : S ≤ (4:ℝ)^ν*R^ν*(M+F) := by
    dsimp only [S]
    have h := add_le_add hess (hfshort.trans hFmass)
    rw [hpow] at h
    nlinarith only [h]
  change 0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ S ∧ S ≤ (4:ℝ)^ν*R^ν*(M+F)
  exact ⟨hM0,hF0,hS0,hSbound⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution LocalEnergy.Weak

/-- For the data in the statement, the local forced-flux estimate applies to
the original spatial gradient; local weak-gradient uniqueness identifies it
with the gradient in the flux estimate. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.exists_original_forced_flux_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (R : ℝ) (_hR : 0 < R) (b T : ℝ) (_hbt : b < T),
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (V : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G →
      ContinuousOn (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => V (y.1,y.2.val)) (D ×ˢ Set.univ) →
      (∃ K : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |V (y.1,y.2.val)| ≤ K) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ)) →
      (∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ V (y.1,y.2.val)) →
      MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
      (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d) →
      let S := essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, V (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
      (T-b)*S^(p.val-2) ≤ c*R^((n:ℝ)*(p.val-2)+p.val) →
      Integrable (fun y => ‖G y‖^(p.val-1))
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ∧
      (∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
        C*(T-b)^(1/((n:ℝ)*(p.val-2)+p.val))*
          S^(1+(p.val-2)/((n:ℝ)*(p.val-2)+p.val)) := by
  obtain ⟨c,C,hc,hC,H⟩ := PParabolic.forcedFlux_bound n hn p hp2
  refine ⟨c,C,hc,hC,?_⟩
  intro R hR b T hbt
  dsimp only
  intro P V G f hraw hcont hbound hshare hnonneg hf hf0 henergy hsmall
  obtain ⟨A,Gu,hA,hAshare,hgi,hfinal⟩ :=
    H R hR b T hbt P (fun y => V (y.1,y.2.val)) f hcont hbound hshare
      hnonneg hf hf0 henergy hsmall
  let D := PParabolic.euclideanBall (n := n) (4*R)
  have hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => A (x,t.val)) := by
    filter_upwards [hAshare] with t ht
    exact ht.symm
  have hVm := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hraw.value_memLp).aestronglyMeasurable
  have hAm := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hA.value_memLp).aestronglyMeasurable
  have hlo := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => V (y.1,y.2.val)) (fun y => A (y.1,y.2.val)) hVm hAm
    (hsec.mono fun _ ht => ht.mono fun _ hx => hx.le)
  have hhi := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => A (y.1,y.2.val)) (fun y => V (y.1,y.2.val)) hAm hVm
    (hsec.mono fun _ ht => ht.mono fun _ hx => hx.ge)
  have he : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] A := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp
    filter_upwards [hlo,hhi] with y hy hz
    exact le_antisymm hy hz
  have hgrad : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T] Gu :=
    PParabolic.Regularity.Internal.Necessity.replacement_local_gradient_transfer p R hR b T V A G Gu hraw (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hA)) he
  have hpow : (fun y => ‖G y‖^(p.val-1)) =ᵐ[
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T] (fun y => ‖Gu y‖^(p.val-1)) :=
    hgrad.mono fun _ h => congrArg (fun z : PParabolic.HilbertVec n => ‖z‖^(p.val-1)) h
  refine ⟨hgi.congr hpow.symm, ?_⟩
  rw [integral_congr_ae hpow]
  exact hfinal
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open LocalEnergy.Weak

/-- Bounded compactly supported source data have genuine whole-cylinder L1
membership. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.bounded_compact_forcing_integrable {n : ℕ} {b T : ℝ}
    (f : PParabolic.Space n × ℝ → ℝ)
    (hf : MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T))
    (hc : ∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T, y ∉ K → f y = 0) :
    Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T
  obtain ⟨K, hK, hzero⟩ := hc
  have hm : μ ≤ (volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ) := by
    dsimp [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    rw [Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hfinite : μ K ≠ ⊤ := by
    have h := (hm K).trans_lt (hK.measure_lt_top :
      ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) K < ⊤)
    exact h.ne
  have hi : MemLp (K.indicator f) 1 μ :=
    (hf.indicator hK.isClosed.measurableSet.nullMeasurableSet).mono_exponent_of_measure_support_ne_top
      (fun y hy => indicator_of_notMem hy f) hfinite le_top
  have heq : K.indicator f =ᵐ[μ] f := by
    filter_upwards [hzero] with y hy
    by_cases hyK : y ∈ K
    · exact indicator_of_mem hyK f
    · rw [indicator_of_notMem hyK f, hy hyK]
  exact (memLp_one_iff_integrable.mp hi).congr heq

end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution LocalEnergy.Weak LocalEnergy.Weak.Trace

/-- Whole-space energy and the original H path restrict to each bounded open
spatial set and initial time window, with the original forced equation and
physical gradient. -/
private theorem whole_space_forced_window_data
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    {b T : ℝ} (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
    (A : Set (PParabolic.Space n)) (ho : IsOpen A) (hb : Bornology.IsBounded A)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b T U G)
    (he : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hf : MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T))
    (hf0 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y)
    (P : PParabolic.FunctionSpaces.Evolution.HPath Set.univ b T)
    (hP : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,s.val)) :
    let Pw := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (subset_univ A) (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P le_rfl t.property.2)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p A b t.val U G ∧
    PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p A b t.val U f G ∧
    MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b t.val) ∧
    MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b t.val => f (y.1,y.2.val)) ⊤
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure A b t.val) ∧
    (∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b t.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure A b t.val, 0 ≤ f (y.1,y.2.val)) ∧
    (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val,
      (Pw.interior s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => U (x,s.val)) ∧
    ∃ z : PParabolic.FunctionSpaces.Evolution.Time b t.val → PParabolic.Sobolev p ho,
      ∃ d : PParabolic.FunctionSpaces.Evolution.Time b t.val → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp Pw z d ∧
        PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp
          (fun y => f (y.1,y.2.val)) z d ∧
        ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val,
          ((z s).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => G (x,s.val) := by
  let Pw := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (subset_univ A) (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P le_rfl t.property.2)
  let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
  have htime : Ioo b t.val ⊆ Ioo b T := fun _ hs => ⟨hs.1,hs.2.trans_le t.property.2⟩
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b t.val ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) htime
  have hE' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p A b t.val U G := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) (subset_univ A) htime)
  have he' : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p A b t.val U f G :=
    he.restrict (subset_univ A) le_rfl t.property.2
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure A) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b t.val)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b t.val) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure A).prod (volume.restrict (Ioo b t.val))))
  have hfTop : MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b t.val) := hf.mono_measure hmeasure
  have hf' : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b t.val) := hfTop.mono_exponent le_top
  have hfT := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hfTop
  have hf0' : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b t.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure A b t.val, 0 ≤ f (y.1,y.2.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr (ae_mono hmeasure hf0)
  have hPtime : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val,
      ((PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P le_rfl t.property.2).interior s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ]
        fun x => U (x,s.val) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion le_rfl t.property.2).ae hP
  have hP' : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val,
      (Pw.interior s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure A] fun x => U (x,s.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath_raw (subset_univ A) _ hPtime
  obtain ⟨z,d,hfull,heq,hgrad⟩ := PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.exists_forced_full_energy_witness_of_raw hn p ho hb hp
    U f G hE' hf' he' Pw hP'
  exact ⟨hE',he',hf',hfT,hf0',hP',z,d,hfull,heq,hgrad⟩
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- The two source critical identities transfer a mass bound on B(4R) to the
forced-flux smallness condition and cancel the radius in the normalized flux. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.growth_flux_scaling_algebra
    (n : ℕ) (p R S H t T c C₀ C₁ : ℝ)
    (hp : 2 < p) (hR : 0 < R) (hS : 0 ≤ S) (hH : 0 ≤ H)
    (ht : 0 ≤ t) (htT : t ≤ T) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hSbound : S ≤ (4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p) * R^(PParabolic.Capacity.Internal.Necessity.growthNu n p) * H)
    (hsmall : T*H^(p-2) ≤ c / ((4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p))^(p-2)) :
    t*S^(p-2) ≤ c*R^(PParabolic.Capacity.Internal.Necessity.growthLambda n p) ∧
    R^(-PParabolic.Capacity.Internal.Necessity.growthNu n p) * (C₀/R) *
        (C₁*t^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p)*S^(1+(p-2)/PParabolic.Capacity.Internal.Necessity.growthLambda n p)) ≤
      (C₀*C₁*((4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p))^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p)) *
        T^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p)*H^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p) := by
  let ν := PParabolic.Capacity.Internal.Necessity.growthNu n p
  let L := PParabolic.Capacity.Internal.Necessity.growthLambda n p
  let a := p-2
  let A := (4:ℝ)^ν
  let α := 1+a/L
  have ha : 0 < a := by dsimp [a]; linarith
  have hν : 0 < ν := by
    dsimp [ν]
    rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p hp).1]
    positivity
  have hL : 0 < L := by dsimp [L, PParabolic.Capacity.Internal.Necessity.growthLambda]; positivity
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hrel : ν*a = L := (PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p hp).2.1
  have hrel₂ : ν*α = ν+1 := (PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p hp).2.2.1
  have hα : α = 1+1/ν := by
    dsimp [α]
    rw [← hrel]
    field_simp
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hT : 0 ≤ T := ht.trans htT
  have hSbound' : S ≤ A*R^ν*H := hSbound
  have hsmall' : T*H^a ≤ c/A^a := hsmall
  have hAa : 0 < A^a := Real.rpow_pos_of_pos hA _
  have hsmall₂ : A^a*(T*H^a) ≤ c := by
    have h := (le_div_iff₀ hAa).mp hsmall'
    nlinarith
  have hpowSmall : (A*R^ν*H)^a = A^a*R^L*H^a := by
    rw [Real.mul_rpow (mul_nonneg hA.le (Real.rpow_nonneg hR.le _)) hH,
      Real.mul_rpow hA.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le, hrel]
  have hsmallResult : t*S^a ≤ c*R^L := by
    calc
      t*S^a ≤ T*S^a := mul_le_mul_of_nonneg_right htT (Real.rpow_nonneg hS _)
      _ ≤ T*(A*R^ν*H)^a := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hS hSbound' ha.le) hT
      _ = (A^a*(T*H^a))*R^L := by rw [hpowSmall]; ring
      _ ≤ c*R^L := mul_le_mul_of_nonneg_right hsmall₂ (Real.rpow_nonneg hR.le _)
  have hpowFlux : (A*R^ν*H)^α = A^α*R^(ν+1)*H^α := by
    rw [Real.mul_rpow (mul_nonneg hA.le (Real.rpow_nonneg hR.le _)) hH,
      Real.mul_rpow hA.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le, hrel₂]
  have hTpow : t^(1/L) ≤ T^(1/L) :=
    Real.rpow_le_rpow ht htT (one_div_nonneg.mpr hL.le)
  have hSpow : S^α ≤ (A*R^ν*H)^α := Real.rpow_le_rpow hS hSbound' hα0
  have hprod : t^(1/L)*S^α ≤ T^(1/L)*(A*R^ν*H)^α :=
    mul_le_mul hTpow hSpow (Real.rpow_nonneg hS _) (Real.rpow_nonneg hT _)
  have hfactor : 0 ≤ R^(-ν)*(C₀/R)*C₁ := by positivity
  have hcancel : R^(-ν)*R^(ν+1) = R := by
    rw [← Real.rpow_add hR, show -ν+(ν+1) = (1:ℝ) by ring, Real.rpow_one]
  have hfluxResult : R^(-ν)*(C₀/R)*(C₁*t^(1/L)*S^α) ≤
      (C₀*C₁*A^α)*T^(1/L)*H^α := by
    calc
      _ = (R^(-ν)*(C₀/R)*C₁)*(t^(1/L)*S^α) := by ring
      _ ≤ (R^(-ν)*(C₀/R)*C₁)*(T^(1/L)*(A*R^ν*H)^α) :=
        mul_le_mul_of_nonneg_left hprod hfactor
      _ = (C₀*C₁*A^α)*T^(1/L)*H^α := by
        rw [hpowFlux]
        have hratio : R^(-ν)*(C₀/R)*R^(ν+1) = C₀ := by
          calc
            _ = C₀*(R^(-ν)*R^(ν+1))/R := by ring
            _ = C₀ := by rw [hcancel]; field_simp
        calc
          _ = (R^(-ν)*(C₀/R)*R^(ν+1))*(C₁*A^α*T^(1/L)*H^α) := by ring
          _ = _ := by rw [hratio]; ring
  constructor
  · exact hsmallResult
  · change R^(-ν)*(C₀/R)*(C₁*t^(1/L)*S^α) ≤
      (C₀*C₁*A^(1+1/ν))*T^(1/L)*H^(1+1/ν)
    rw [← hα]
    exact hfluxResult
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution LocalEnergy.Weak LocalEnergy.Weak.Trace

/-- The displayed cutoff mass estimate on each original whole-space time
window, with the literal source L1 traces and original physical gradient. -/
private theorem exists_whole_space_cutoff_mass_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (p : PParabolic.Exponent)
      (b T : ℝ) (hbt : b < T)
      (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b T U G →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y) →
      ∀ (Q : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ s, ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Q s x) →
      (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val)) →
      ∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (_hbt' : b < t.val) (R : ℝ) (_hR : 0 < R),
      ∃ η : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ PParabolic.euclideanBall (2*R) ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall R, η x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ C/R) ∧
        (∫ x in PParabolic.euclideanBall R, (Q t : PParabolic.Space n → ℝ) x) ≤
          (∫ x in PParabolic.euclideanBall (2*R), (Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.Space n → ℝ) x) +
          (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val) +
          C/R * ∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val := by
  obtain ⟨C,hC,HC⟩ := PParabolic.Boundary.Internal.Necessity.exists_raw_forced_cutoff_mass_constant
  refine ⟨C,hC,?_⟩
  intro n p b T hbt U f G hE he hf hf0 Q hQ0 hQ t hbt' R hR
  let D := PParabolic.euclideanBall (n := n) (2*R)
  let Qw : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b t.val, Lp ℝ 1 (volume : Measure (PParabolic.Space n))) :=
    ⟨fun s => Q (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion le_rfl t.property.2 s),
      Q.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hQw0 : ∀ s, ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Qw s x := fun s => hQ0 _
  have hQwt : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val,
      (Qw (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,s.val) := by
    filter_upwards [(PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion le_rfl t.property.2).ae hQ] with s hs
    exact ae_mono Measure.restrict_le_self hs
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t.val ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ _) (fun _ hs => ⟨hs.1,hs.2.trans_le t.property.2⟩)
  have hf0w : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t.val, 0 ≤ f y := ae_mono hmeasure hf0
  have htime : Ioo b t.val ⊆ Ioo b T := fun _ hs => ⟨hs.1,hs.2.trans_le t.property.2⟩
  have hEw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b t.val U G := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) (subset_univ D) htime)
  have hew : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p D b t.val U f G :=
    he.restrict (subset_univ D) le_rfl t.property.2
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) (2*R)).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b t.val)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t.val) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b t.val))))
  have hfw : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t.val) :=
    (hf.mono_measure hmeasure).mono_exponent le_top
  obtain ⟨η,hη,hηc,hηs,hη01,hηone,hηg,hmass⟩ :=
    HC n p R hR b t.val hbt' U f G hEw hew hfw hf0w Qw hQw0 hQwt
  have hterm : Qw (PParabolic.FunctionSpaces.Evolution.terminalTime hbt') = Q t := by
    change Q (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion le_rfl t.property.2 (PParabolic.FunctionSpaces.Evolution.terminalTime hbt')) = Q t
    congr 1
  have hinit : Qw (PParabolic.FunctionSpaces.Evolution.initialTime hbt') = Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) := by
    change Q (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion le_rfl t.property.2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt')) = Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt)
    congr 1
  refine ⟨η,hη,hηc,hηs,hη01,hηone,hηg,?_⟩
  rw [hterm,hinit] at hmass
  exact hmass
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution LocalEnergy.Weak LocalEnergy.Weak.Trace

/-- The source cutoff and forced-flux estimates give the normalized ball
bound at every positive radius and every interior time, with constants fixed
before the original whole-space data. -/
private theorem exists_whole_space_normalized_growth_bound
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c C₁ C₂ cf Cf : ℝ, 0 < c ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < cf ∧ 0 < Cf ∧
    ∀ (b T : ℝ) (hbt : b < T) (ρ : ℝ) (_hρ : 0 < ρ)
      (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b T U G →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) →
      (∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, y ∉ K → f y = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y) →
      ContinuousOn U (Set.univ ×ˢ Ioo b T) →
      (∃ K : ℝ, ∀ y ∈ Set.univ ×ˢ Ioo b T, |U y| ≤ K) →
      (∀ y ∈ Set.univ ×ˢ Ioo b T, 0 ≤ U y) →
      ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath Set.univ b T),
      (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (P.interior s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,s.val)) →
      ∀ (Q : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ s, ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Q s x) →
      (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val)) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x)) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T)) →
    let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x))
    let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
    let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
      Set.range (fun r : {r : ℝ // ρ ≤ r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, v x)
    let N := fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => sSup (A (Q s))
    let M := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => sSup (N '' {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | s.val ≤ t.val})
    ∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (_hbt' : b < t.val) (R : ℝ) (_hρR : ρ ≤ R),
    let S := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b t.val => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R)))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val) + ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b t.val
    0 ≤ S ∧ S ≤ (4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*(M t+F) ∧
    ((T-b)*(M t+F)^(p.val-2) ≤ c →
      (t.val-b)*S^(p.val-2) ≤ cf*R^(PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) ∧
      (∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val) ≤
        Cf*(t.val-b)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*S^(1+(p.val-2)/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) ∧
      R^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * (∫ x in PParabolic.euclideanBall R, Q t x) ≤
        C₁*(N₀+F) + C₂*(T-b)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*
          (M t+F)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val)) := by
  obtain ⟨C₀,hC₀,HC⟩ := exists_whole_space_cutoff_mass_constant
  obtain ⟨cf,Cf,hcf,hCf,HF⟩ := PParabolic.Boundary.Internal.Necessity.exists_original_forced_flux_bound n hn p hp2
  let ν := PParabolic.Capacity.Internal.Necessity.growthNu n p.val
  let L := PParabolic.Capacity.Internal.Necessity.growthLambda n p.val
  let A₄ := (4:ℝ)^ν
  let α := 1+1/ν
  let c := cf/A₄^(p.val-2)
  let C₁ := (2:ℝ)^ν
  let C₂ := C₀*Cf*A₄^α
  have hν : 0 < ν := by dsimp [ν]; rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p.val hp2).1]; positivity
  have hL : 0 < L := by dsimp [L,PParabolic.Capacity.Internal.Necessity.growthLambda]; positivity
  have hA₄ : 0 < A₄ := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < c := div_pos hcf (Real.rpow_pos_of_pos hA₄ _)
  have hC₁ : 0 < C₁ := Real.rpow_pos_of_pos (by norm_num) _
  have hC₂ : 0 < C₂ := mul_pos (mul_pos hC₀ hCf) (Real.rpow_pos_of_pos hA₄ _)
  refine ⟨c,C₁,C₂,cf,Cf,hc,hC₁,hC₂,hcf,hCf,?_⟩
  intro b T hbt ρ hρ U f G hE he hf hfcompact hf0 hcont hbound hU0 P hP Q hQ0 hQ hN0 hF
  dsimp only
  intro t hbt' R hρR
  let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x))
  let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
  let Arho := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
    Set.range (fun r : {r : ℝ // ρ ≤ r} =>
      r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, v x)
  let N : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → ℝ := fun s => sSup (Arho (Q s))
  let M : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → ℝ := fun s => sSup (N '' {a : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | a.val ≤ s.val})
  let D := PParabolic.euclideanBall (n := n) (4*R)
  let S := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b t.val => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val) + ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b t.val
  have hR : 0 < R := hρ.trans_le hρR
  have hfint := PParabolic.Boundary.Internal.Necessity.bounded_compact_forcing_integrable f hf hfcompact
  have hbudget := PParabolic.Boundary.Internal.Necessity.growth_source_budget_bound hbt p.val ρ hp2 hρ Q hQ0 U hQ f hfint hf0 hF t hbt' R hρR
  change 0 ≤ M t ∧ 0 ≤ F ∧ 0 ≤ S ∧ S ≤ A₄*R^ν*(M t+F) at hbudget
  have hH : 0 ≤ M t+F := add_nonneg hbudget.1 hbudget.2.1
  refine ⟨hbudget.2.2.1,hbudget.2.2.2,?_⟩
  intro hsmall
  have hsmall' : (T-b)*(M t+F)^(p.val-2) ≤ cf/A₄^(p.val-2) := hsmall
  have hscale := PParabolic.Boundary.Internal.Necessity.growth_flux_scaling_algebra n p.val R S (M t+F) (t.val-b) (T-b)
    cf C₀ Cf hp2 hR hbudget.2.2.1 hH (sub_nonneg.mpr hbt'.le)
    (sub_le_sub_right t.property.2 b) hC₀.le hCf.le hbudget.2.2.2 hsmall'
  let Pw := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (subset_univ D) (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P le_rfl t.property.2)
  obtain ⟨hEw,_hew,_hfw,hfT,hf0T,hPshare,z,d,hfull,heq,_hgrad⟩ :=
    whole_space_forced_window_data hn p hp2 t D (PParabolic.Analysis.isOpen_euclideanBall (4*R))
      (PParabolic.Analysis.isBounded_euclideanBall (4*R)) U f G hE he hf hf0 P hP
  have hshare : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val,
      (fun x => U (x,s.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (Pw.interior s : PParabolic.Space n → ℝ) :=
    hPshare.mono fun _ h => h.symm
  have hcontw : ContinuousOn (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b t.val => U (y.1,y.2.val))
      (D ×ˢ Set.univ) := by
    apply hcont.comp
    · exact (by fun_prop : Continuous (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b t.val => (y.1,y.2.val))).continuousOn
    · intro y _
      exact ⟨mem_univ _,y.2.property.1,y.2.property.2.trans_le t.property.2⟩
  have hboundw : ∃ K : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b t.val, y.1 ∈ D → |U (y.1,y.2.val)| ≤ K := by
    obtain ⟨K,hK⟩ := hbound
    exact ⟨K,fun y _ => hK _ ⟨mem_univ _,y.2.property.1,y.2.property.2.trans_le t.property.2⟩⟩
  have hU0w : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b t.val, y.1 ∈ D → 0 ≤ U (y.1,y.2.val) :=
    fun y _ => hU0 _ ⟨mem_univ _,y.2.property.1,y.2.property.2.trans_le t.property.2⟩
  have hsmallS : (t.val-b)*(essSup
      (fun s : PParabolic.FunctionSpaces.Evolution.Time b t.val => ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val) +
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b t.val, f (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b t.val))^(p.val-2)
      ≤ cf*R^L := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b t.val f]
    exact hscale.1
  obtain ⟨_hgin,hflux⟩ := HF R hR b t.val hbt' Pw U G
    (fun y => f (y.1,y.2.val)) hEw hcontw hboundw hshare hU0w hfT hf0T
    ⟨z,d,hfull,heq⟩ hsmallS
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b t.val f] at hflux
  change (∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val) ≤
    Cf*(t.val-b)^(1/L)*S^(1+(p.val-2)/L) at hflux
  obtain ⟨η,hη,hηc,hηs,hη01,hηone,hηg,hmass⟩ :=
    HC n p b T hbt U f G hE he hf hf0 Q hQ0 hQ t hbt' R hR
  have hfirst := PParabolic.Boundary.Internal.Necessity.growth_initial_and_source_terms p.val b T t.val R t.property.2 hR
    (Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (hQ0 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) f hfint hf0 hN0 hF
  have hfirst' : (∫ x in PParabolic.euclideanBall (n := n) (2*R), Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) +
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val) ≤ C₁*R^ν*(N₀+F) :=
    hfirst.2.2.2.2
  have hmass' : (∫ x in PParabolic.euclideanBall R, Q t x) ≤ C₁*R^ν*(N₀+F) +
      C₀/R * ∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val := by
    linarith only [hmass,hfirst']
  have hRpow : 0 ≤ R^(-ν) := Real.rpow_nonneg hR.le _
  have hfactor : 0 ≤ R^(-ν)*(C₀/R) := mul_nonneg hRpow (div_nonneg hC₀.le hR.le)
  have hscaled := mul_le_mul_of_nonneg_left hmass' hRpow
  rw [mul_add] at hscaled
  have hfluxscaled := mul_le_mul_of_nonneg_left hflux hfactor
  have hcancel : R^(-ν)*R^ν = 1 := by
    rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
  have hfirstNorm : R^(-ν)*(C₁*R^ν*(N₀+F)) = C₁*(N₀+F) := by
    calc
      _ = C₁*(R^(-ν)*R^ν)*(N₀+F) := by ring
      _ = _ := by rw [hcancel,mul_one]
  have hfluxNorm : R^(-ν)*(C₀/R)*(Cf*(t.val-b)^(1/L)*S^(1+(p.val-2)/L)) ≤
      C₂*(T-b)^(1/L)*(M t+F)^α := hscale.2
  refine ⟨hscale.1,hflux,?_⟩
  change R^(-ν) * (∫ x in PParabolic.euclideanBall R, Q t x) ≤
    C₁*(N₀+F)+C₂*(T-b)^(1/L)*(M t+F)^α
  rw [hfirstNorm] at hscaled
  nlinarith only [hscaled,hfluxscaled,hfluxNorm]
end Wiener.Necessity
end

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution LocalEnergy.Weak LocalEnergy.Weak.Trace

/-- Whole-space cutoff-growth estimates for a nonnegative energy solution with
continuous L¹ traces. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.exists_whole_space_growth_bootstrap
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val) :
    ∃ c C₀ C₁ C₂ cf Cf : ℝ,
      0 < c ∧ 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < cf ∧ 0 < Cf ∧
    ∀ (b T : ℝ) (hbt : b < T) (ρ : ℝ) (_hρ : 0 < ρ)
      (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b T U G →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) →
      (∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, y ∉ K → f y = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y) →
      ContinuousOn U (Set.univ ×ˢ Ioo b T) →
      (∃ K : ℝ, ∀ y ∈ Set.univ ×ˢ Ioo b T, |U y| ≤ K) →
      (∀ y ∈ Set.univ ×ˢ Ioo b T, 0 ≤ U y) →
      ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath Set.univ b T),
      (∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (P.interior s : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,s.val)) →
      ∀ (Q : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, Lp ℝ 1 (volume : Measure (PParabolic.Space n)))),
      (∀ s, ∀ᵐ x ∂(volume : Measure (PParabolic.Space n)), 0 ≤ Q s x) →
      (∀ s : PParabolic.FunctionSpaces.Evolution.Time b T,
        (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val)) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x)) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T)) →
    let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x))
    let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
    let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
      Set.range (fun r : {r : ℝ // ρ ≤ r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, v x)
    let N := fun s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => sSup (A (Q s))
    let M := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => sSup (N '' {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | s.val ≤ t.val})
    (∀ t, BddAbove (A (Q t))) ∧
    (∀ t s, |N t-N s| ≤ ρ^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*‖Q t-Q s‖) ∧
    Continuous N ∧
    (∀ t, ∃ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val ∧ M t = N s) ∧ Continuous M ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (_hbt' : b < t.val) (R : ℝ) (_hR : 0 < R),
      ∃ η : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ PParabolic.euclideanBall (2*R) ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall R, η x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ C₀/R) ∧
        (∫ x in PParabolic.euclideanBall R, Q t x) ≤
          (∫ x in PParabolic.euclideanBall (2*R), Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) +
          (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val) +
          C₀/R * ∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (R : ℝ) (_hR : 0 < R),
      (∫ x in PParabolic.euclideanBall (2*R), Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) +
        (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val) ≤
          C₁*R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*(N₀+F)) ∧
    (∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (_hbt' : b < t.val) (R : ℝ) (_hρR : ρ ≤ R),
      let S := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b t.val =>
        ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val) +
          ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b t.val
      0 ≤ S ∧ S ≤ (4:ℝ)^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*R^(PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*(M t+F) ∧
      ((T-b)*(M t+F)^(p.val-2) ≤ c →
        (t.val-b)*S^(p.val-2) ≤ cf*R^(PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) ∧
        (∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val) ≤
          Cf*(t.val-b)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*S^(1+(p.val-2)/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) ∧
        R^(-PParabolic.Capacity.Internal.Necessity.growthNu n p.val)*(∫ x in PParabolic.euclideanBall R, Q t x) ≤
          C₁*(N₀+F) + C₂*(T-b)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*
            (M t+F)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val))) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, (T-b)*(M t+F)^(p.val-2) ≤ c →
      M t ≤ C₁*(N₀+F) + C₂*(T-b)^(1/PParabolic.Capacity.Internal.Necessity.growthLambda n p.val)*
        (M t+F)^(1+1/PParabolic.Capacity.Internal.Necessity.growthNu n p.val)) := by
  obtain ⟨C₀,hC₀,HC⟩ := Wiener.Necessity.exists_whole_space_cutoff_mass_constant
  obtain ⟨c,C₁,C₂,cf,Cf,hc,hC₁,hC₂,hcf,hCf,Hnorm⟩ :=
    Wiener.Necessity.exists_whole_space_normalized_growth_bound n hn p hp2
  let ν := PParabolic.Capacity.Internal.Necessity.growthNu n p.val
  let L := PParabolic.Capacity.Internal.Necessity.growthLambda n p.val
  let C₁' := max C₁ (max 1 ((2:ℝ)^ν))
  have hC₁' : 0 < C₁' := hC₁.trans_le (le_max_left _ _)
  have hC₁le : C₁ ≤ C₁' := le_max_left _ _
  have hC₁one : 1 ≤ C₁' := (le_max_left (1:ℝ) ((2:ℝ)^ν)).trans (le_max_right _ _)
  have hC₁two : (2:ℝ)^ν ≤ C₁' := (le_max_right (1:ℝ) ((2:ℝ)^ν)).trans (le_max_right _ _)
  refine ⟨c,C₀,C₁',C₂,cf,Cf,hc,hC₀,hC₁',hC₂,hcf,hCf,?_⟩
  intro b T hbt ρ hρ U f G hE he hf hfcompact hf0 hcont hbound hU0 P hP Q hQ0 hQall hN0 hF
  have hQ : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed s) : PParabolic.Space n → ℝ) =ᵐ[volume] fun x => U (x,s.val) :=
    Filter.Eventually.of_forall hQall
  dsimp only
  let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x))
  let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val^(-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
  let A := fun (v : Lp ℝ 1 (volume : Measure (PParabolic.Space n))) =>
    Set.range (fun r : {r : ℝ // ρ ≤ r} =>
      r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, v x)
  let N : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → ℝ := fun s => sSup (A (Q s))
  let M : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → ℝ := fun t => sSup (N '' {s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | s.val ≤ t.val})
  have hν : 0 < ν := by dsimp [ν]; rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p.val hp2).1]; positivity
  have hL : 0 < L := by dsimp [L,PParabolic.Capacity.Internal.Necessity.growthLambda]; positivity
  have hfint := PParabolic.Boundary.Internal.Necessity.bounded_compact_forcing_integrable f hf hfcompact
  have hfirst0 := PParabolic.Boundary.Internal.Necessity.growth_initial_and_source_terms p.val b T b ρ hbt.le hρ
    (Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (hQ0 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) f hfint hf0 hN0 hF
  have hN₀0 : 0 ≤ N₀ := hfirst0.1
  have hF0 : 0 ≤ F := hfirst0.2.1
  have hB0 : 0 ≤ N₀+F := add_nonneg hN₀0 hF0
  have htrace := PParabolic.Boundary.Internal.Necessity.restricted_growth_trace_properties hbt p.val ρ hp2 hρ Q
  change (∀ t, BddAbove (A (Q t))) ∧
    (∀ t s, |N t-N s| ≤ ρ^(-ν)*‖Q t-Q s‖) ∧ Continuous N ∧
    (∀ t, ∃ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val ∧ M t = N s) ∧ Continuous M at htrace
  have hNnonneg (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : 0 ≤ N s := by
    have hm : 0 ≤ ∫ x in PParabolic.euclideanBall (n := n) ρ, Q s x :=
      integral_nonneg_of_ae (ae_mono Measure.restrict_le_self (hQ0 s))
    have hv : 0 ≤ ρ^(-ν)*(∫ x in PParabolic.euclideanBall (n := n) ρ, Q s x) :=
      mul_nonneg (Real.rpow_nonneg hρ.le _) hm
    exact hv.trans (le_csSup (htrace.1 s) ⟨⟨ρ,le_rfl⟩,rfl⟩)
  have hMBdd (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : BddAbove (N '' {a : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | a.val ≤ s.val}) := by
    have hI : IsCompact {a : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | a.val ≤ s.val} := by
      apply isCompact_univ.of_isClosed_subset
      · exact isClosed_le continuous_subtype_val continuous_const
      · exact subset_univ _
    exact (hI.image htrace.2.2.1).bddAbove
  have hMnonneg (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : 0 ≤ M s :=
    (hNnonneg s).trans (le_csSup (hMBdd s) ⟨s,show s.val ≤ s.val from le_rfl,rfl⟩)
  have hMmono (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hst : s.val ≤ t.val) : M s ≤ M t := by
    apply csSup_le (show (N '' {a : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | a.val ≤ s.val}).Nonempty from
      ⟨N (PParabolic.FunctionSpaces.Evolution.initialTime hbt),PParabolic.FunctionSpaces.Evolution.initialTime hbt,s.property.1,rfl⟩)
    rintro _ ⟨a,ha,rfl⟩
    exact le_csSup (hMBdd t) ⟨a,ha.trans hst,rfl⟩
  have hNinit : N (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ≤ N₀ := by
    let : Nonempty {r : ℝ // ρ ≤ r} := ⟨⟨ρ,le_rfl⟩⟩
    apply csSup_le (Set.range_nonempty (fun r : {r : ℝ // ρ ≤ r} =>
      r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x))
    rintro _ ⟨r,rfl⟩
    exact le_csSup hN0 ⟨⟨r.val,hρ.trans_le r.property⟩,rfl⟩
  have hcut : ∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hbt' : b < t.val) (R : ℝ) (hR : 0 < R),
      ∃ η : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ PParabolic.euclideanBall (2*R) ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall R, η x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient η x‖ ≤ C₀/R) ∧
        (∫ x in PParabolic.euclideanBall R, Q t x) ≤
          (∫ x in PParabolic.euclideanBall (2*R), Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) +
          (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val) +
          C₀/R * ∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val :=
    HC n p b T hbt U f G hE he hf hf0 Q hQ0 hQ
  have hfirst : ∀ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (R : ℝ), 0 < R →
      (∫ x in PParabolic.euclideanBall (2*R), Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) +
        (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val) ≤ C₁'*R^ν*(N₀+F) := by
    intro t R hR
    have hh := PParabolic.Boundary.Internal.Necessity.growth_initial_and_source_terms p.val b T t.val R t.property.2 hR
      (Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (hQ0 (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) f hfint hf0 hN0 hF
    have hsum : (∫ x in PParabolic.euclideanBall (n := n) (2*R), Q (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) +
        (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val) ≤
          (2:ℝ)^ν*R^ν*(N₀+F) := hh.2.2.2.2
    have hfac : 0 ≤ R^ν*(N₀+F) := mul_nonneg (Real.rpow_nonneg hR.le _) hB0
    have hmul := mul_le_mul_of_nonneg_right hC₁two hfac
    nlinarith only [hsum,hmul]
  have hwindow (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hbt' : b < t.val) (R : ℝ) (hρR : ρ ≤ R) :
      let S := essSup (fun s : PParabolic.FunctionSpaces.Evolution.Time b t.val =>
        ∫ x, U (x,s.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R))) (PParabolic.FunctionSpaces.Evolution.timeMeasure b t.val) +
          ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b t.val
      0 ≤ S ∧ S ≤ (4:ℝ)^ν*R^ν*(M t+F) ∧
      ((T-b)*(M t+F)^(p.val-2) ≤ c →
        (t.val-b)*S^(p.val-2) ≤ cf*R^L ∧
        (∫ y, ‖G y‖^(p.val-1) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b t.val) ≤
          Cf*(t.val-b)^(1/L)*S^(1+(p.val-2)/L) ∧
        R^(-ν)*(∫ x in PParabolic.euclideanBall R, Q t x) ≤
          C₁'*(N₀+F)+C₂*(T-b)^(1/L)*(M t+F)^(1+1/ν)) := by
    have hh := Hnorm b T hbt ρ hρ U f G hE he hf hfcompact hf0 hcont hbound hU0
      P hP Q hQ0 hQ hN0 hF t hbt' R hρR
    dsimp only at hh ⊢
    refine ⟨hh.1,hh.2.1,?_⟩
    intro hs
    obtain ⟨hsS,hflux,hnorm⟩ := hh.2.2 hs
    refine ⟨hsS,hflux,?_⟩
    have hmul := mul_le_mul_of_nonneg_right hC₁le hB0
    exact hnorm.trans (by linarith only [hmul])
  have hbootstrap (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T)
      (hsmall : (T-b)*(M t+F)^(p.val-2) ≤ c) :
      M t ≤ C₁'*(N₀+F)+C₂*(T-b)^(1/L)*(M t+F)^(1+1/ν) := by
    obtain ⟨s,hst,hMt⟩ := htrace.2.2.2.1 t
    by_cases hsb : s.val = b
    · have hsinit : s = PParabolic.FunctionSpaces.Evolution.initialTime hbt := Subtype.ext hsb
      rw [hsinit] at hMt
      have hBbound : N₀ ≤ C₁'*(N₀+F) := by nlinarith [hC₁one,hN₀0,hF0,hB0]
      have hExtra : 0 ≤ C₂*(T-b)^(1/L)*(M t+F)^(1+1/ν) :=
        mul_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg (sub_nonneg.mpr hbt.le) _))
          (Real.rpow_nonneg (add_nonneg (hMnonneg t) hF0) _)
      linarith only [hMt,hNinit,hBbound,hExtra]
    · have hspos : b < s.val := lt_of_le_of_ne s.property.1 (Ne.symm hsb)
      have hMsMt : M s ≤ M t := hMmono s t hst
      have hHs0 : 0 ≤ M s+F := add_nonneg (hMnonneg s) hF0
      have hHle : M s+F ≤ M t+F := add_le_add hMsMt le_rfl
      have hsmallS : (T-b)*(M s+F)^(p.val-2) ≤ c :=
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hHs0 hHle (by linarith))
          (sub_nonneg.mpr hbt.le)).trans hsmall
      have hα0 : 0 ≤ 1+1/ν := by positivity
      have hpower : (M s+F)^(1+1/ν) ≤ (M t+F)^(1+1/ν) :=
        Real.rpow_le_rpow hHs0 hHle hα0
      have hfac : 0 ≤ C₂*(T-b)^(1/L) := mul_nonneg hC₂.le (Real.rpow_nonneg (sub_nonneg.mpr hbt.le) _)
      have hpower' := mul_le_mul_of_nonneg_left hpower hfac
      let : Nonempty {r : ℝ // ρ ≤ r} := ⟨⟨ρ,le_rfl⟩⟩
      have hNs : N s ≤ C₁'*(N₀+F)+C₂*(T-b)^(1/L)*(M t+F)^(1+1/ν) := by
        apply csSup_le (Set.range_nonempty (fun r : {r : ℝ // ρ ≤ r} =>
          r.val^(-ν) * ∫ x in PParabolic.euclideanBall r.val, Q s x))
        rintro _ ⟨r,rfl⟩
        have hr := hwindow s hspos r.val r.property
        have hnorm := (hr.2.2 hsmallS).2.2
        nlinarith only [hnorm,hpower']
      linarith only [hMt,hNs]
  change (∀ t, BddAbove (A (Q t))) ∧
    (∀ t s, |N t-N s| ≤ ρ^(-ν)*‖Q t-Q s‖) ∧ Continuous N ∧
    (∀ t, ∃ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val ∧ M t = N s) ∧ Continuous M ∧ _
  exact ⟨htrace.1,htrace.2.1,htrace.2.2.1,htrace.2.2.2.1,htrace.2.2.2.2,
    hcut,hfirst,hwindow,hbootstrap⟩
end Wiener.Necessity
end
