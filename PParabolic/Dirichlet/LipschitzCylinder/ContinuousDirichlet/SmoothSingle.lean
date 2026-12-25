/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import Mathlib.Analysis.Calculus.Deriv.Prod
public import PParabolic.Supersolutions.Classes
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
public import PParabolic.Elliptic.PoissonTimeData
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.LateralCapData
public import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.BottomBarriers
public import PParabolic.Analysis.SmoothCompactApproximation
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
public import PParabolic.Equation.Evolution.PositivePartEnergyComparison
public import PParabolic.Equation.Evolution.PositivePartTestAdapter
public import PParabolic.Supersolutions.Comparison.ContinuousLocalComparison
public import PParabolic.Equation.Replacement.Order.BoundaryNorm
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.IntegratedEquation
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.FundamentalTheorem
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletReflexivity
public import PParabolic.Equation.Weak.Trace.LocalizedDual
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Equation.Weak.Testing.NonnegativeDensity
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.Regularity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.LateralBarriers
public import PParabolic.Elliptic.EllipticBoundaryDecay.SingularClock

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff

open Set MeasureTheory Filter
open Wiener.Replacement Wiener.Evolution
open scoped Topology ENNReal ContDiff

namespace Wiener.LocalEnergy.Weak
open Evolution

/-- Full physical energy supplies the raw local carrier on its open cylinder. -/
private theorem HasEnergyOn.toRawOpen {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo a b) u G := by
  obtain ⟨hLocal, hG⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := h)).open_carriers
  exact PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hLocal.1 hG

/-- The original weak equation and the raw physical carrier are equivalent. -/
theorem _root_.PParabolic.Dirichlet.Internal.LocalEnergy.Weak.weakSolution_iff_exists_raw_equation {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.IsWeakSolution p U u ↔
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z ∂volume.restrict U) = 0 := by
  constructor
  · rintro ⟨hLocal, G, hG, heq⟩
    exact ⟨G, PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hLocal.1 hG, heq⟩
  · rintro ⟨G, hG, heq⟩
    exact ⟨hG.localBochnerSobolev, G, hG.coherent, heq⟩

end Wiener.LocalEnergy.Weak

namespace Wiener.Evolution
open LocalEnergy.Weak

/-- The original fixed spatial tests determine an absolutely continuous
dual-valued path, with the actual dual derivative and every closed increment. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative.exists_dual_absolutelyContinuous_representative
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a b : ℝ} (hab : a < b)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D a b} {d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb}
    (h : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hb hp U d)
    (hd : Integrable d (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) :
    ∃ P : ℝ → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb,
      AbsolutelyContinuousOnInterval P a b ∧
      (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := hD) (hb := hb) hp
        (U.interior t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b] (fun t => P t.val) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, HasDerivAt P (d t) t.val) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, s.val ≤ t.val →
        P t.val - P s.val = ∫ τ, d τ ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hi : Integrable (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := hD)
      (hb := hb) hp (U.interior t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := hD) (hb := hb) hp).integrable_comp
      (memLp_one_iff_integrable.mp (U.memLp_interior 1))
  apply PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_absolutelyContinuous_representative hab hi hd
  intro L θ hθ hcθ hsθ
  obtain ⟨v, hv⟩ := PParabolic.FunctionSpaces.DirichletSpace.surjective_inclusionInDoubleDual
    (hn := hn) (p := p) (ho := hD) (hb := hb) L
  rw [← hv]
  exact h v θ hθ hcθ hsθ

/-- An original full energy witness has jointly measurable physical value and
gradient fields, full cylinder energy, and the original interior H slices. -/
private theorem IsFullEnergyWitness.exists_raw_energy_representative
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a b : ℝ}
    {U : PParabolic.FunctionSpaces.Evolution.HPath D a b} {z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD}
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb}
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hb hp U z d) :
    ∃ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo a b) u G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.fst : PParabolic.Space n → ℝ) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) := by
  obtain ⟨V, H, _hVsm, _hHsm, hV, hH, hrep⟩ :=
    PParabolic.Equation.Internal.Replacement.exists_full_energy_joint_representatives hn p D hD hb hp a b U z d h
  let u : PParabolic.Space n × ℝ → ℝ := fun y =>
    if ht : y.2 ∈ Ioo a b then V (y.1, ⟨y.2, ht⟩) else 0
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if ht : y.2 ∈ Ioo a b then H (y.1, ⟨y.2, ht⟩) else 0
  have hu (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time a b) : u (x,t.val) = V (x,t) := by
    simp only [u, dif_pos t.property]
  have hG (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time a b) : G (x,t.val) = H (x,t) := by
    simp only [G, dif_pos t.property]
  have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G := by
    refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp ?_, PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp ?_, ?_⟩
    · simpa only [hu] using hV
    · simpa only [hG] using hH
    · apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
      filter_upwards [hrep] with t ht
      simpa only [hu, hG] using ht.2.2.2
  refine ⟨u, G, henergy, (Wiener.LocalEnergy.Weak.HasEnergyOn.toRawOpen (h := henergy)), ?_⟩
  filter_upwards [hrep] with t ht
  simpa only [hu, hG] using ⟨ht.1, ht.2.1, ht.2.2.1⟩

/-- The full evolution equation and original dual time derivative imply the
homogeneous identity on every fixed Dirichlet spatial test and smooth time test. -/
private theorem IsFullEnergyWitness.homogeneous_tensor_identity
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a b : ℝ}
    {U : PParabolic.FunctionSpaces.Evolution.HPath D a b} {z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD}
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb}
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hb hp U z d)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hD hb hp (fun _ => 0) z d)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p hD hb) (θ : ℝ → ℝ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a b) :
    (∫ t, inner ℝ (U.interior t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t, (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) (v.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) * θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
  rw [h.2.2.2 v θ hθ hcθ hsθ, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [heq] with t ht
  have hv := ht v
  simp only [zero_mul, integral_zero] at hv
  rw [show d t v = -(∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
    (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) from eq_neg_of_add_eq_zero_left hv]
  ring

end Wiener.Evolution


namespace Wiener.Replacement
open Evolution LocalEnergy.Weak

/-- The original all-spatial-test equation integrates against the Dirichlet
profile of a compact smooth joint test, with its physical gradient. -/
private theorem SatisfiesForcedEquation.integrated_joint_test
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a b : ℝ}
    {z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD}
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb}
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hD hb hp (fun _ => 0) z d)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a b))
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hscalar : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (ψ t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t.val)) :
    (∫ t, d t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      (∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    inferInstanceAs (IsFiniteMeasure
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a b))))
  let f : PParabolic.Space n × ℝ → ℝ := fun y =>
    inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)
  have hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hE.gradient_memLp
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q _)
  have hmap : MeasurePreserving (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := a) (T := b))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime a b).measurable, PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D a b⟩
  have hft : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => f (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := (hmap.integrable_comp hf.1).mpr hf
  have hdψ : Integrable (fun t => d t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hψ
  have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      d t (ψ t) + (∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
    filter_upwards [heq, hG, hscalar] with t ht hGt hψt
    have hgψ := PParabolic.Equation.Internal.Evolution.dirichlet_gradient_eq_joint_test φ.property.1 φ.property.2.1
      φ.property.2.2 t.val (ψ t) hψt
    have hsp : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) ((ψ t).gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) = ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hGt, hgψ] with x hx hψx
      simp only [f, hx, hψx]
    have htψ := ht (ψ t)
    simpa only [zero_mul, integral_zero, hsp] using htψ
  have hfub : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
      ∫ t, ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D a b f]
    simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using
      (integral_prod_symm (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => f (y.1,y.2.val)) hft)
  change (∫ t, d t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) + (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0
  rw [hfub, ← integral_add hdψ hft.integral_prod_right]
  exact (integral_congr_ae hpoint).trans (integral_zero _ _)

end Wiener.Replacement

namespace Wiener.Evolution
open LocalEnergy LocalEnergy.Weak

/-- Every compact smooth joint test has an actual Bochner Dirichlet profile.
The spatial support and the profile are constructed from the test itself. -/
private theorem exists_dirichlet_profile_of_compact_joint_test
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (a b : ℝ)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a b)) :
    ∃ ψ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb,
      MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        (ψ t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t.val) := by
  obtain ⟨l, hlc, hlv, _hlg⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth p hD hb
      φ.val φ.property.1 φ.property.2.1
  have hK : IsCompact (Prod.fst '' tsupport φ.val) :=
    φ.property.2.1.isCompact.image continuous_fst
  have hKD : Prod.fst '' tsupport φ.val ⊆ D := by
    rintro x ⟨y, hy, rfl⟩
    exact (φ.property.2.2 hy).1
  obtain ⟨χ, hχ, hcχ, hsχ, _hχ01, hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hD hKD
  have hχ1 : ∀ x ∈ Prod.fst '' tsupport φ.val, χ x = 1 :=
    subset_of_mem_nhdsSet hχone
  let ψ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb := fun t =>
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb χ (hχ.of_le (by simp)) hcχ hsχ (l t.val)
  refine ⟨ψ, ?_, ?_⟩
  · exact PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_cutoffProfile χ (hχ.of_le (by simp)) hcχ hsχ
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction hlc p.q)
  · intro t
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb χ (hχ.of_le (by simp))
      hcχ hsχ (l t.val), hlv t.val] with x hx hlx
    change (ψ t).scalarLp x = χ x * (l t.val).val.fst x at hx
    rw [hx, hlx]
    by_cases hz : φ.val (x,t.val) = 0
    · rw [hz, mul_zero]
    · rw [hχ1 x ⟨(x,t.val), subset_tsupport φ.val hz, rfl⟩, one_mul]

end Wiener.Evolution


namespace Wiener.Replacement
open Evolution

/-- A smooth lifting gives a homogeneous full-energy solution with
reconstruction on every closed time slice. -/
theorem _root_.PParabolic.Dirichlet.Internal.Replacement.exists_smooth_lifted_full_energy_witness
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpRange : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hDl : PParabolic.Analysis.HasLipschitzBoundary D) (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (a b : ℝ) (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D) :
    ∃ (W U : PParabolic.FunctionSpaces.Evolution.HPath D a b) (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD)
      (d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb),
      PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hb he hab F q W ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hb he U z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hD hb he (fun _ => 0) z d ∧
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => W t x + F.toFun (x,t.val)) := by
  obtain ⟨W, hW, _huniq, L, U, l, s, w, du, hL, hU, _hinit,
    _hl, hs, _hw, hdu, hrep, hder, hflux⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_unique_smooth_lifted_solution n hn p hpRange D hD hb hDl he a b hab F q
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hb he U s du :=
    ⟨hs, hdu, hrep.mono (fun t ht => ht.2.2.2.2), hder⟩
  have hforce : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hD hb he (fun _ => 0) s du := by
    filter_upwards [hflux] with t ht
    intro v
    simpa only [zero_mul, integral_zero] using (ht v).2
  refine ⟨W, U, s, du, hW, hfull, hforce, ?_⟩
  intro t
  have hUt : U t = W t + L t := by
    rw [hU]
    rfl
  rw [hUt]
  filter_upwards [hL t, Lp.coeFn_add (W t) (L t)] with x hLx hadd
  rw [hadd, Pi.add_apply, hLx]

end Wiener.Replacement


namespace Wiener.Evolution
open LocalEnergy.Weak

/-- A compact smooth joint test has actual supported-smooth Dirichlet
classes on all spatial slices, with their scalar and physical gradient data. -/
private theorem exists_supported_smooth_joint_section
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) {a b : ℝ}
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ D ×ˢ Ioo a b) :
    ∃ ψ : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb,
      (∀ t, (ψ t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => φ (x,t))) ∧
      (∀ t, (ψ t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => φ (x,t))) := by
  classical
  let ψ : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb := fun t =>
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (fun x => φ (x,t))
      (hφ.comp (contDiff_id.prodMk contDiff_const))
      (HasCompactSupport.of_support_subset_isCompact
        (hcφ.isCompact.image continuous_fst)
        (by
          intro x hx
          change φ (x,t) ≠ 0 at hx
          exact ⟨(x,t), subset_tsupport φ hx, rfl⟩))
      (by
        intro x hx
        have hK : IsCompact (Prod.fst '' tsupport φ) :=
          hcφ.isCompact.image continuous_fst
        have hsupp : Function.support (fun x => φ (x,t)) ⊆ Prod.fst '' tsupport φ := by
          intro y hy
          change φ (y,t) ≠ 0 at hy
          exact ⟨(y,t), subset_tsupport φ hy, rfl⟩
        have hts : tsupport (fun x => φ (x,t)) ⊆ Prod.fst '' tsupport φ := by
          intro y hy
          obtain ⟨z, hz, hzy⟩ := closure_minimal hsupp hK.isClosed hy
          exact ⟨z, hz, hzy⟩
        obtain ⟨z, hz, hzy⟩ := hts hx
        have hzD := (hφD hz).1
        rw [hzy] at hzD
        exact hzD)
  refine ⟨ψ, ?_, ?_⟩
  · intro t
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ofSupportedSmooth_value_ae
      (fun x => φ (x,t)) (hφ.comp (contDiff_id.prodMk contDiff_const)) _ _
  · intro t
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ofSupportedSmooth_gradient_ae
      (fun x => φ (x,t)) (hφ.comp (contDiff_id.prodMk contDiff_const)) _ _

end Wiener.Evolution

namespace Wiener.Evolution

/-- Absolutely continuous dual and Dirichlet paths have an absolutely
continuous scalar duality pairing. -/
private theorem AbsolutelyContinuousOnInterval.continuousLinearDual_apply
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {F : ℝ → V →L[ℝ] ℝ} {v : ℝ → V}
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t => F t (v t)) a b := by
  obtain ⟨CF0, hCF0⟩ := isCompact_uIcc.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨Cv0, hCv0⟩ := isCompact_uIcc.exists_bound_of_continuousOn hv.continuousOn
  let CF : ℝ := |CF0| + 1
  let Cv : ℝ := |Cv0| + 1
  have hCFpos : 0 < CF := by dsimp [CF]; positivity
  have hCvpos : 0 < Cv := by dsimp [Cv]; positivity
  have hCF (t : ℝ) (ht : t ∈ uIcc a b) : ‖F t‖ ≤ CF := by
    have h := hCF0 t ht
    dsimp only [CF]
    linarith [le_abs_self CF0]
  have hCv (t : ℝ) (ht : t ∈ uIcc a b) : ‖v t‖ ≤ Cv := by
    have h := hCv0 t ht
    dsimp only [Cv]
    linarith [le_abs_self Cv0]
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δF, hδF, hFsmall⟩ :=
    (absolutelyContinuousOnInterval_iff F a b).mp hF (ε / (2 * Cv))
      (div_pos hε (mul_pos (by norm_num) hCvpos))
  obtain ⟨δv, hδv, hvsmall⟩ :=
    (absolutelyContinuousOnInterval_iff v a b).mp hv (ε / (2 * CF))
      (div_pos hε (mul_pos (by norm_num) hCFpos))
  refine ⟨min δF δv, lt_min hδF hδv, ?_⟩
  intro E hE hlen
  have hlenF :
      (∑ i ∈ Finset.range E.1, dist ((E.2 i).1) ((E.2 i).2)) < δF :=
    lt_of_lt_of_le hlen (min_le_left _ _)
  have hlenv :
      (∑ i ∈ Finset.range E.1, dist ((E.2 i).1) ((E.2 i).2)) < δv :=
    lt_of_lt_of_le hlen (min_le_right _ _)
  have hpwise (i : ℕ) (hi : i ∈ Finset.range E.1) :
      dist (F (E.2 i).1 (v (E.2 i).1)) (F (E.2 i).2 (v (E.2 i).2)) ≤
        CF * dist (v (E.2 i).1) (v (E.2 i).2) +
          Cv * dist (F (E.2 i).1) (F (E.2 i).2) := by
    have hs := (hE.1 i hi).1
    have ht := (hE.1 i hi).2
    have heq : F (E.2 i).1 (v (E.2 i).1) - F (E.2 i).2 (v (E.2 i).2) =
        F (E.2 i).1 (v (E.2 i).1 - v (E.2 i).2) +
          (F (E.2 i).1 - F (E.2 i).2) (v (E.2 i).2) := by
      simp only [map_sub, sub_apply]
      abel
    rw [dist_eq_norm, heq]
    calc
      ‖F (E.2 i).1 (v (E.2 i).1 - v (E.2 i).2) +
          (F (E.2 i).1 - F (E.2 i).2) (v (E.2 i).2)‖ ≤
        ‖F (E.2 i).1‖ * ‖v (E.2 i).1 - v (E.2 i).2‖ +
          ‖F (E.2 i).1 - F (E.2 i).2‖ * ‖v (E.2 i).2‖ := by
            calc
              _ ≤ ‖F (E.2 i).1 (v (E.2 i).1-v (E.2 i).2)‖ +
                  ‖(F (E.2 i).1-F (E.2 i).2) (v (E.2 i).2)‖ := norm_add_le _ _
              _ ≤ _ := add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ CF * dist (v (E.2 i).1) (v (E.2 i).2) +
          Cv * dist (F (E.2 i).1) (F (E.2 i).2) := by
            rw [dist_eq_norm, dist_eq_norm]
            apply add_le_add
            · exact mul_le_mul_of_nonneg_right (hCF _ hs) (norm_nonneg _)
            · calc
                ‖F (E.2 i).1 - F (E.2 i).2‖ * ‖v (E.2 i).2‖ ≤
                    ‖F (E.2 i).1 - F (E.2 i).2‖ * Cv :=
                      mul_le_mul_of_nonneg_left (hCv _ ht) (norm_nonneg _)
                _ = Cv * ‖F (E.2 i).1 - F (E.2 i).2‖ := by ring
  calc
    (∑ i ∈ Finset.range E.1,
        dist (F (E.2 i).1 (v (E.2 i).1)) (F (E.2 i).2 (v (E.2 i).2))) ≤
      CF * (∑ i ∈ Finset.range E.1, dist (v (E.2 i).1) (v (E.2 i).2)) +
        Cv * (∑ i ∈ Finset.range E.1, dist (F (E.2 i).1) (F (E.2 i).2)) := by
          calc
            _ ≤ ∑ i ∈ Finset.range E.1,
                (CF * dist (v (E.2 i).1) (v (E.2 i).2) +
                  Cv * dist (F (E.2 i).1) (F (E.2 i).2)) :=
                    Finset.sum_le_sum fun i hi => hpwise i hi
            _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ < CF * (ε / (2 * CF)) + Cv * (ε / (2 * Cv)) := by
          apply add_lt_add
          · exact (mul_lt_mul_of_pos_left (hvsmall E hE hlenv) hCFpos)
          · exact (mul_lt_mul_of_pos_left (hFsmall E hE hlenF) hCvpos)
    _ = ε := by field_simp; ring

end Wiener.Evolution

namespace Wiener.Evolution

/-- Product-rule integration by parts for an AC dual path and an AC test path.
The derivative of the dual path is paired with the moving test itself. -/
private theorem integral_dual_pairing_ac_ibp
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (hab : a < b)
    {P d : ℝ → V →L[ℝ] ℝ} {ψ ψdot : ℝ → V}
    (hP : AbsolutelyContinuousOnInterval P a b)
    (hψ : AbsolutelyContinuousOnInterval ψ a b)
    (hPd : ∀ᵐ t ∂volume.restrict (Ioo a b), HasDerivAt P (d t) t)
    (hψd : ∀ t ∈ Icc a b, HasDerivAt ψ (ψdot t) t)
    (hdi : Integrable (fun t => d t (ψ t)) (volume.restrict (Ioo a b)))
    (hPψd : Integrable (fun t => P t (ψdot t)) (volume.restrict (Ioo a b)))
    (hψa : ψ a = 0) (hψb : ψ b = 0) :
    (∫ t in Ioo a b, d t (ψ t) ∂volume) +
      (∫ t in Ioo a b, P t (ψdot t) ∂volume) = 0 := by
  have hprod : AbsolutelyContinuousOnInterval (fun t => P t (ψ t)) a b :=
    Wiener.Evolution.AbsolutelyContinuousOnInterval.continuousLinearDual_apply hP hψ
  have hder : ∀ᵐ t ∂volume.restrict (Ioo a b),
      deriv (fun s => P s (ψ s)) t = d t (ψ t) + P t (ψdot t) := by
    filter_upwards [hPd, ae_restrict_mem measurableSet_Ioo] with t ht htI
    have h := ht.clm_apply (hψd t (Ioo_subset_Icc_self htI))
    rw [h.deriv]
  have hinterval : (∫ t in a..b, deriv (fun s => P s (ψ s)) t) = 0 := by
    rw [hprod.integral_deriv_eq_sub]
    simp only [hψa, hψb, map_zero, sub_self]
  have hset : (∫ t in Ioo a b, deriv (fun s => P s (ψ s)) t ∂volume) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    exact hinterval
  rw [integral_congr_ae hder] at hset
  rw [integral_add hdi hPψd] at hset
  exact hset

end Wiener.Evolution

namespace Wiener.Evolution

private theorem timeMeasure_integral_comp {a b : ℝ} (f : ℝ → ℝ) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = ∫ x in Ioo a b, f x :=
  integral_subtype_comap measurableSet_Ioo f

/-- The AC product rule on the open-time carrier. -/
private theorem integral_dual_pairing_time_ac_ibp
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (hab : a < b)
    {P : ℝ → V →L[ℝ] ℝ} {d : PParabolic.FunctionSpaces.Evolution.Time a b → V →L[ℝ] ℝ}
    {ψ ψdot : ℝ → V}
    (hP : AbsolutelyContinuousOnInterval P a b)
    (hψ : AbsolutelyContinuousOnInterval ψ a b)
    (hPd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, HasDerivAt P (d t) t.val)
    (hψd : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, HasDerivAt ψ (ψdot t.val) t.val)
    (hdi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => d t (ψ t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hPψd : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => P t.val (ψdot t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hψa : ψ a = 0) (hψb : ψ b = 0) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t (ψ t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, P t.val (ψdot t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = 0 := by
  have hprod : AbsolutelyContinuousOnInterval (fun t => P t (ψ t)) a b :=
    Wiener.Evolution.AbsolutelyContinuousOnInterval.continuousLinearDual_apply hP hψ
  have hder : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      deriv (fun s => P s (ψ s)) t.val = d t (ψ t.val) + P t.val (ψdot t.val) := by
    filter_upwards [hPd] with t ht
    have h := ht.clm_apply (hψd t)
    rw [h.deriv]
  have hI : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, deriv (fun s => P s (ψ s)) t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = 0 := by
    rw [timeMeasure_integral_comp, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le, hprod.integral_deriv_eq_sub]
    simp only [hψa, hψb, map_zero, sub_self]
  rw [integral_congr_ae hder] at hI
  rw [integral_add hdi hPψd] at hI
  exact hI

end Wiener.Evolution

namespace Wiener.Evolution
open LocalEnergy LocalEnergy.Weak

private theorem memLp_parametric_hasDerivAt
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (g dg : ℝ → α → E)
    (hg : ∀ s, MemLp (g s) p.q μ)
    (hdg : ∀ s, MemLp (dg s) p.q μ)
    (hpoint : ∀ x s, HasDerivAt (fun r => g r x) (dg s x) s)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ s x, ‖dg s x‖ ≤ C) (t : ℝ) :
    HasDerivAt (fun s => (hg s).toLp (g s)) ((hdg t).toLp (dg t)) t := by
  rw [hasDerivAt_iff_tendsto]
  apply tendsto_iff_seq_tendsto.mpr
  intro v hv
  let raw (j : ℕ) (x : α) :=
    g (v j) x - g t x - (v j - t) • dg t x
  let rem (j : ℕ) (x : α) :=
    if v j = t then 0 else (v j - t)⁻¹ • raw j x
  have hraw (j : ℕ) : MemLp (raw j) p.q μ := by
    dsimp [raw]
    exact ((hg (v j)).sub (hg t)).sub ((hdg t).const_smul (v j - t))
  have hrem (j : ℕ) : MemLp (rem j) p.q μ := by
    by_cases hj : v j = t
    · simp [rem, hj]
    · have hm := (hraw j).const_smul ((v j - t)⁻¹)
      have hEq : ((v j - t)⁻¹ • raw j) =ᵐ[μ] rem j := by
        filter_upwards with x
        simp [rem, hj, Pi.smul_apply]
      exact (memLp_congr_ae hEq).mp hm
  have hLip (j : ℕ) (x : α) : ‖g (v j) x - g t x‖ ≤ C * ‖v j - t‖ := by
    have hdif (s : ℝ) : DifferentiableAt ℝ (fun r => g r x) s := (hpoint x s).differentiableAt
    have hder (s : ℝ) : ‖deriv (fun r => g r x) s‖ ≤ C := by
      rw [(hpoint x s).deriv]
      exact hbound s x
    have hb := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hdif y) (fun y _ => hder y) (Set.mem_univ t) (Set.mem_univ (v j))
    exact hb
  have hremBound (j : ℕ) : ∀ x, ‖rem j x‖ ≤ 2*C := by
    intro x
    by_cases hj : v j = t
    · simp [rem, hj]
      positivity
    · have hden : 0 < ‖v j - t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hj)
      have hfirst : ‖(v j - t)⁻¹ • (g (v j) x - g t x)‖ ≤ C := by
        rw [norm_smul, norm_inv]
        calc
          ‖v j - t‖⁻¹ * ‖g (v j) x - g t x‖ ≤
              ‖v j - t‖⁻¹ * (C * ‖v j - t‖) :=
            mul_le_mul_of_nonneg_left (hLip j x) (inv_nonneg.mpr hden.le)
          _ = C := by field_simp
      have hsecond : ‖(v j - t)⁻¹ • ((v j - t) • dg t x)‖ ≤ C := by
        rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hj), one_smul]
        exact hbound t x
      have hremEq : rem j x =
          (v j - t)⁻¹ • (g (v j) x - g t x) - (v j - t)⁻¹ • ((v j - t) • dg t x) := by
        dsimp [rem, raw]
        rw [if_neg hj, smul_sub]
      rw [hremEq]
      calc
        _ ≤ C + C := norm_sub_le _ _ |>.trans (add_le_add hfirst hsecond)
        _ = 2*C := by ring
  have hpointNorm (x : α) : Tendsto (fun j => ‖rem j x‖) atTop (𝓝 0) := by
    have hcrit := (hasDerivAt_iff_tendsto).mp (hpoint x t)
    have hcritSeq := hcrit.comp hv
    have heq (j : ℕ) : ‖rem j x‖ =
        ‖v j - t‖⁻¹ * ‖g (v j) x - g t x - (v j - t) • dg t x‖ := by
      by_cases hj : v j = t
      · simp [rem, raw, hj]
      · simp [rem, raw, hj, norm_smul, norm_inv]
    exact hcritSeq.congr' (Eventually.of_forall fun j => (heq j).symm)
  have hremPoint (x : α) : Tendsto (fun j => rem j x) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa using hpointNorm x
  have hlim : Tendsto (fun j => eLpNorm (rem j) p.q μ) atTop (𝓝 0) :=
    PParabolic.Existence.Internal.tendsto_eLpNorm_of_bounded_pointwise_zero p rem
      (fun j => (hrem j).aestronglyMeasurable) (2*C) (by positivity)
      (fun j => Eventually.of_forall (hremBound j))
      (Eventually.of_forall (fun x => hremPoint x))
  let F : ℝ → Lp E p.q μ := fun s => (hg s).toLp (g s)
  let fd : Lp E p.q μ := (hdg t).toLp (dg t)
  let remLp (j : ℕ) : Lp E p.q μ :=
    if v j = t then 0 else (v j - t)⁻¹ • (F (v j) - F t - (v j - t) • fd)
  have hremLp (j : ℕ) : (hrem j).toLp (rem j) = remLp j := by
    by_cases hj : v j = t
    · simp [remLp, rem, hj]
    · have hrawLp : (hraw j).toLp (raw j) =
          F (v j) - F t - (v j - t) • fd := by
        change (((hg (v j)).sub (hg t)).sub ((hdg t).const_smul (v j - t))).toLp
          (fun x => (g (v j) x - g t x) - (v j - t) • dg t x) = _
        calc
          _ = ((hg (v j)).sub (hg t)).toLp (g (v j) - g t) -
              ((hdg t).const_smul (v j - t)).toLp ((v j - t) • dg t) := by
                exact MemLp.toLp_sub _ _
          _ = ((hg (v j)).toLp (g (v j)) - (hg t).toLp (g t)) -
                (v j - t) • (hdg t).toLp (dg t) := by
                rw [MemLp.toLp_sub (hg (v j)) (hg t),
                  MemLp.toLp_const_smul (v j - t) (hdg t)]
          _ = _ := by rfl
      have hmul : (hrem j).toLp (rem j) =
          (v j - t)⁻¹ • (hraw j).toLp (raw j) := by
        apply Lp.ext
        filter_upwards [(hrem j).coeFn_toLp, (hraw j).coeFn_toLp,
          Lp.coeFn_smul (v j - t)⁻¹ ((hraw j).toLp (raw j))] with
          x hremx hrawx hsmulx
        have hval : rem j x = (v j - t)⁻¹ • raw j x := by
          simp [rem, hj]
        have hlin := congrArg (fun y : E => (v j - t)⁻¹ • y) hrawx.symm
        exact hremx.trans (hval.trans (hlin.trans hsmulx.symm))
      rw [hmul, hrawLp]
      simp [remLp, hj]
  have hnormLp (j : ℕ) : ‖remLp j‖ = ENNReal.toReal (eLpNorm (rem j) p.q μ) := by
    rw [← hremLp j, Lp.norm_toLp]
  have htoReal : Tendsto (fun j => ENNReal.toReal (eLpNorm (rem j) p.q μ))
      atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hlim
  have hnormTendsto : Tendsto (fun j => ‖remLp j‖) atTop (𝓝 0) :=
    htoReal.congr' (Eventually.of_forall fun j => (hnormLp j).symm)
  have htarget (j : ℕ) : ‖remLp j‖ =
      ‖v j - t‖⁻¹ * ‖F (v j) - F t - (v j - t) • fd‖ := by
    by_cases hj : v j = t
    · simp [remLp, hj]
    · simp [remLp, hj, norm_smul, norm_inv]
  exact hnormTendsto.congr' (Eventually.of_forall fun j => htarget j)

private theorem compact_joint_test_slice_gradient_hasDerivAt
    {n : ℕ} {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : PParabolic.Space n) (t : ℝ) :
    HasDerivAt
      (fun s => PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,s)) x)
      (PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y,t)) x) t := by
  have hcoords : HasDerivAt
      (fun s i => fderiv ℝ (fun y => φ (y,s)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
      (fun i => fderiv ℝ (fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    change HasDerivAt
      (fun s => fderiv ℝ (fun y => φ (y,s)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
      (fderiv ℝ (fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) t
    let q : PParabolic.Space n × ℝ := (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
    let r : PParabolic.Space n × ℝ := (0, 1)
    let A : PParabolic.Space n × ℝ → ℝ := fun z => fderiv ℝ φ z q
    have hA : ContDiff ℝ (⊤ : ℕ∞) A := by
      change ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ φ z q)
      exact (hφ.contDiff_fderiv_apply (by simp)).comp
        (contDiff_id.prodMk contDiff_const)
    have hcurve : HasDerivAt (fun s : ℝ => (x,s)) r t := by
      simpa [r] using (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hAt : HasDerivAt (fun s => A (x,s)) (fderiv ℝ A (x,t) r) t :=
      (hA.differentiable (by norm_num) (x,t)).hasFDerivAt.comp_hasDerivAt t hcurve
    have hφ2 : ContDiff ℝ (2 : ℕ∞ω) φ :=
      hφ.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    have hsymm := (hφ2.contDiffAt (x := (x,t))).isSymmSndFDerivAt (by norm_num)
    have hdf : DifferentiableAt ℝ (fderiv ℝ φ) (x,t) :=
      ((hφ2.contDiffAt (x := (x,t))).fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)
    have hAder : fderiv ℝ A (x,t) r =
        fderiv ℝ (fderiv ℝ φ) (x,t) r q := by
      dsimp [A]
      rw [fderiv_clm_apply hdf (differentiableAt_const q)]
      simp
    have htime : fderiv ℝ (fun z : PParabolic.Space n × ℝ => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z)
        (x,t) q = fderiv ℝ (fderiv ℝ φ) (x,t) q r := by
      rw [show (fun z : PParabolic.Space n × ℝ => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z) =
        fun z => fderiv ℝ φ z r by rfl]
      rw [fderiv_clm_apply hdf (differentiableAt_const r)]
      simp
    have hcomm : fderiv ℝ (fderiv ℝ φ) (x,t) r q =
        fderiv ℝ (fderiv ℝ φ) (x,t) q r := hsymm r q
    have hdt : ContDiff ℝ (⊤ : ℕ∞) (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) := by
      change ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ φ z (0,1))
      exact (hφ.contDiff_fderiv_apply (by simp)).comp
        (contDiff_id.prodMk contDiff_const)
    convert hAt using 1
    · funext s
      change fderiv ℝ (fun y => φ (y,s)) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ φ (x,s) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
      have hsec := PParabolic.Equation.Internal.Evolution.smooth_joint_section_gradient hφ s x
      have hsec_i := congrArg (fun v : PParabolic.HilbertVec n => v i) hsec
      simpa [PParabolic.FunctionSpaces.smoothSpatialGradient, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, PParabolic.HilbertVec.ofVec] using hsec_i
    · rw [hAder, hcomm, ← htime]
      have hsec := PParabolic.Equation.Internal.Evolution.smooth_joint_section_gradient hdt t x
      have hsec_i := congrArg (fun v : PParabolic.HilbertVec n => v i) hsec
      simpa [PParabolic.FunctionSpaces.smoothSpatialGradient, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, PParabolic.HilbertVec.ofVec] using hsec_i
  have hv := (PParabolic.HilbertVec.ofVecL n).hasFDerivAt.comp_hasDerivAt t hcoords
  change HasDerivAt
    (fun s => PParabolic.HilbertVec.ofVecL n (fun i => fderiv ℝ (fun y => φ (y,s)) x (PParabolic.FunctionSpaces.Internal.basisVec i)))
    (PParabolic.HilbertVec.ofVecL n (fun i => fderiv ℝ (fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) t
  exact hv

/-- A smooth test's Dirichlet slice has a differentiable Bochner path, with the
physical time derivative as its value profile. -/
private theorem compact_joint_test_C1_dirichlet_profile
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D} {a b : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a b))
    (ξ : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb)
    (hξ : ∀ t : ℝ,
      (ξ t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t)) :
    ∃ ξdot : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb,
      AbsolutelyContinuousOnInterval ξ a b ∧
      (∀ t ∈ Icc a b, HasDerivAt ξ (ξdot t) t) ∧
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ξ t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ξdot t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        (ξdot t.val).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val)) := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hφ := φ.property.1
  have hcφ := φ.property.2.1
  have hsφ := φ.property.2.2
  let q : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ φ.val z (0,1))
    exact (hφ.contDiff_fderiv_apply (by simp)).comp
      (contDiff_id.prodMk contDiff_const)
  have hcq : HasCompactSupport q := by
    exact hcφ.fderiv_apply ℝ (0,1)
  have hsq : tsupport q ⊆ D ×ˢ Ioo a b := by
    exact (tsupport_fderiv_apply_subset ℝ (0,1)).trans hsφ
  obtain ⟨ψ,hψscalar,hψgrad⟩ :=
    exists_supported_smooth_joint_section hn p hD hb φ.val hφ hcφ hsφ
  obtain ⟨ζ,hζscalar,hζgrad⟩ :=
    exists_supported_smooth_joint_section hn p hD hb q hq hcq hsq
  have hξψ (t : ℝ) : ξ t = ψ t := by
    apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
    apply Lp.ext
    exact (hξ t).trans (hψscalar t).symm
  let g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n := fun t x =>
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ.val (y,t)) x
  let dg : ℝ → PParabolic.Space n → PParabolic.HilbertVec n := fun t x =>
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => q (y,t)) x
  have hg (t : ℝ) : MemLp (g t) p.q μ := by
    exact (memLp_congr_ae (hψgrad t)).mp (Lp.memLp (ψ t).gradientLp)
  have hdg (t : ℝ) : MemLp (dg t) p.q μ := by
    exact (memLp_congr_ae (hζgrad t)).mp (Lp.memLp (ζ t).gradientLp)
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
  let Gq : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q
  have hGcont : Continuous G :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hφ.of_le (by norm_num))
  have hGcompact : HasCompactSupport G :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcφ
  obtain ⟨CG,hCG⟩ := hGcont.bounded_above_of_compact_support hGcompact
  have hGqcont : Continuous Gq :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hq.of_le (by norm_num))
  have hGqcompact : HasCompactSupport Gq :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcq
  obtain ⟨CD,hCD⟩ := hGqcont.bounded_above_of_compact_support hGqcompact
  have hgBound (t : ℝ) (x : PParabolic.Space n) : ‖g t x‖ ≤ max CG 0 := by
    rw [show g t x = G (x,t) from by simpa [g,G] using PParabolic.Equation.Internal.Evolution.smooth_joint_section_gradient hφ t x]
    exact (hCG (x,t)).trans (le_max_left _ _)
  have hdgBound (t : ℝ) (x : PParabolic.Space n) : ‖dg t x‖ ≤ max CD 0 := by
    rw [show dg t x = Gq (x,t) from by simpa [dg,Gq] using PParabolic.Equation.Internal.Evolution.smooth_joint_section_gradient hq t x]
    exact (hCD (x,t)).trans (le_max_left _ _)
  have hgCont : ∀ᵐ x ∂μ, Continuous (fun t => g t x) := by
    filter_upwards with x
    convert hGcont.comp (continuous_const.prodMk continuous_id) using 1
    funext t
    exact PParabolic.Equation.Internal.Evolution.smooth_joint_section_gradient hφ t x
  have hdgCont : ∀ᵐ x ∂μ, Continuous (fun t => dg t x) := by
    filter_upwards with x
    convert hGqcont.comp (continuous_const.prodMk continuous_id) using 1
    funext t
    exact PParabolic.Equation.Internal.Evolution.smooth_joint_section_gradient hq t x
  let η : ℝ → PParabolic.FunctionSpaces.GradientLp p D := fun t => (hg t).toLp (g t)
  let ηdot : ℝ → PParabolic.FunctionSpaces.GradientLp p D := fun t => (hdg t).toLp (dg t)
  have hηCont : Continuous η := by
    exact PParabolic.Existence.Internal.Replacement.continuous_spatialLp_of_bounded μ p g hg
      (max CG 0) (le_max_right _ _) (fun t => Eventually.of_forall (hgBound t)) hgCont
  have hηdotCont : Continuous ηdot := by
    exact PParabolic.Existence.Internal.Replacement.continuous_spatialLp_of_bounded μ p dg hdg
      (max CD 0) (le_max_right _ _) (fun t => Eventually.of_forall (hdgBound t)) hdgCont
  have hpoint (x : PParabolic.Space n) (t : ℝ) :
      HasDerivAt (fun s => g s x) (dg t x) t := by
    simpa [g, dg, q] using compact_joint_test_slice_gradient_hasDerivAt hφ x t
  have hηder (t : ℝ) : HasDerivAt η (ηdot t) t := by
    simpa [η, ηdot] using
      memLp_parametric_hasDerivAt p g dg hg hdg hpoint
        (max CD 0) (le_max_right _ _) hdgBound t
  let rangeIso := PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv
    (hn := hn) (p := p) (ho := hD) (hb := hb)
  have hηmem (t : ℝ) : η t ∈ PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule
      (hn := hn) (p := p) (ho := hD) (hb := hb) := by
    rw [PParabolic.FunctionSpaces.DirichletSpace.mem_gradientRangeSubmodule]
    exact ⟨ψ t, by
      apply Lp.ext
      exact (hψgrad t).trans (hg t).coeFn_toLp.symm⟩
  have hηdotmem (t : ℝ) : ηdot t ∈ PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule
      (hn := hn) (p := p) (ho := hD) (hb := hb) := by
    rw [PParabolic.FunctionSpaces.DirichletSpace.mem_gradientRangeSubmodule]
    exact ⟨ζ t, by
      apply Lp.ext
      exact (hζgrad t).trans (hdg t).coeFn_toLp.symm⟩
  let ηrange : ℝ → PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule
      (hn := hn) (p := p) (ho := hD) (hb := hb) := fun t => ⟨η t,hηmem t⟩
  let ηdotrange : ℝ → PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule
      (hn := hn) (p := p) (ho := hD) (hb := hb) := fun t => ⟨ηdot t,hηdotmem t⟩
  let profile : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb := fun t => rangeIso.symm (ηrange t)
  let profileDot : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb := fun t => rangeIso.symm (ηdotrange t)
  have hψProfile (t : ℝ) : ψ t = profile t := by
    symm
    apply (PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv_symm_eq_iff
      (hn := hn) (p := p) (ho := hD) (hb := hb) (ηrange t) (ψ t)).2
    apply Lp.ext
    exact (hg t).coeFn_toLp.trans (hψgrad t).symm
  have hζDot (t : ℝ) : ζ t = profileDot t := by
    symm
    apply (PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv_symm_eq_iff
      (hn := hn) (p := p) (ho := hD) (hb := hb) (ηdotrange t) (ζ t)).2
    apply Lp.ext
    exact (hdg t).coeFn_toLp.trans (hζgrad t).symm
  have hηrangeCont : Continuous ηrange := by
    apply continuous_induced_rng.mpr
    exact hηCont
  have hηdotrangeCont : Continuous ηdotrange := by
    apply continuous_induced_rng.mpr
    exact hηdotCont
  have hprofileCont : Continuous profile := by
    exact rangeIso.symm.continuous.comp hηrangeCont
  have hprofileDotCont : Continuous profileDot := by
    exact rangeIso.symm.continuous.comp hηdotrangeCont
  have hηrangeDer (t : ℝ) : HasDerivAt ηrange (ηdotrange t) t := by
    rw [hasDerivAt_iff_tendsto]
    apply tendsto_iff_seq_tendsto.mpr
    intro v hv
    have hcrit := ((hasDerivAt_iff_tendsto).mp (hηder t)).comp hv
    simpa [Function.comp_def, ηrange, ηdotrange] using hcrit
  have hprofileDer (t : ℝ) : HasDerivAt profile (profileDot t) t := by
    dsimp [profile, profileDot]
    exact rangeIso.symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt
      |>.comp_hasDerivAt t (hηrangeDer t)
  have hξProfile (t : ℝ) : ξ t = profile t := (hξψ t).trans (hψProfile t)
  have hξder (t : ℝ) : HasDerivAt ξ (profileDot t) t := by
    apply (hprofileDer t).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall hξProfile
  have hdotCompact : IsCompact (profileDot '' uIcc a b) :=
    isCompact_uIcc.image hprofileDotCont
  obtain ⟨C,hC⟩ := hdotCompact.isBounded.exists_norm_le
  have hderBound (t : ℝ) (ht : t ∈ uIcc a b) :
      ‖deriv ξ t‖ ≤ max C 0 := by
    rw [(hξder t).deriv]
    exact (hC (profileDot t) ⟨t,ht,rfl⟩).trans (le_max_left _ _)
  have hLip : LipschitzOnWith (max C 0).toNNReal ξ (uIcc a b) := by
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le
    · intro t ht
      exact (hξder t).differentiableAt
    · intro t ht
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right C 0)]
      exact hderBound t ht
    · exact convex_uIcc a b
  have hAC : AbsolutelyContinuousOnInterval ξ a b :=
    hLip.absolutelyContinuousOnInterval
  have hProfileLp : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => profile t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction hprofileCont p.q
  have hξLp : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ξ t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    exact (memLp_congr_ae (Eventually.of_forall fun t : PParabolic.FunctionSpaces.Evolution.Time a b => hξProfile t.val)).mpr
      hProfileLp
  have hDotLp : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => profileDot t.val) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction hprofileDotCont p.q
  have hscalarDot (t : ℝ) :
      (profileDot t).scalarLp =ᵐ[μ] fun x => q (x,t) := by
    rw [← hζDot t]
    exact hζscalar t
  refine ⟨profileDot,hAC,?_,hξLp,hDotLp,?_⟩
  · intro t ht
    exact hξder t
  · intro t
    exact hscalarDot t.val


/-- Integration by parts against a compact smooth joint test. The moving
Dirichlet section is the literal smooth spatial slice of the test. -/
private theorem HasDistributionalTimeDerivative.compact_joint_test_pairing
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a b : ℝ} (hab : a < b)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D a b} {d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb}
    (h : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hb hp U d)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (u : PParabolic.Space n × ℝ → ℝ) (hu : MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ))
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a b))
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hscalar : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (ψ t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t.val)) :
    (∫ t, d t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ y, u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  obtain ⟨P,hPAC,hPeq,hPd,_hPinc⟩ :=
    h.exists_dual_absolutelyContinuous_representative hab (hd.integrable p.dual.q_one_lt.le)
  obtain ⟨ξ,hξscalar,_hξgradient⟩ :=
    exists_supported_smooth_joint_section hn p hD hb φ.val φ.property.1
      φ.property.2.1 φ.property.2.2
  obtain ⟨ξdot,hξAC,hξder,hξLp,hξdotLp,hξdotScalar⟩ :=
    compact_joint_test_C1_dirichlet_profile φ ξ hξscalar
  have hξa : ξ a = 0 := by
    have hφa (x : PParabolic.Space n) : φ.val (x,a) = 0 := by
      by_contra hne
      have hs := φ.property.2.2 (subset_tsupport φ.val hne)
      exact (lt_irrefl a) hs.2.1
    apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
    rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_zero]
    apply Lp.ext
    filter_upwards [hξscalar a, Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    rw [hx, hφa x, hz]
    simp only [Pi.zero_apply]
  have hξb : ξ b = 0 := by
    have hφb (x : PParabolic.Space n) : φ.val (x,b) = 0 := by
      by_contra hne
      have hs := φ.property.2.2 (subset_tsupport φ.val hne)
      exact (lt_irrefl b) hs.2.2
    apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
    rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_zero]
    apply Lp.ext
    filter_upwards [hξscalar b, Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    rw [hx, hφb x, hz]
    simp only [Pi.zero_apply]
  have hψξ : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ψ t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      (fun t => ξ t.val) := by
    filter_upwards [hscalar, (ae_of_all _ (fun t => hξscalar t.val))] with t hψt hξt
    apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
    apply Lp.ext
    exact hψt.trans hξt.symm
  have hdi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => d t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hψ
  have hdiξ : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => d t (ξ t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hξLp
  have hdiEq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t (ξ t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards [hψξ] with t ht
    exact congrArg (fun v => d t v) ht
  have hPξdot : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => P t.val (ξdot t.val))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    let clamp : ℝ → ℝ := fun t => max a (min b t)
    have hclampC : Continuous clamp :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp (t : ℝ) : clamp t ∈ Icc a b := by
      constructor <;> dsimp [clamp] <;> order
    have hPcont : ContinuousOn P (Icc a b) := by
      simpa only [uIcc, min_eq_left hab.le, max_eq_right hab.le] using hPAC.continuousOn
    have hMaps : MapsTo clamp univ (Icc a b) := by
      intro t _
      exact hclamp t
    have hPext : Continuous (fun t : ℝ => P (clamp t)) := by
      apply continuousOn_univ.mp
      exact hPcont.comp hclampC.continuousOn hMaps
    have hPmem : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => P t.val) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
      have hm := PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := a) (T := b) hPext p.dual.q
      have hEq : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => P (clamp t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
          (fun t => P t.val) := Eventually.of_forall (fun t => by
        simp [clamp, min_eq_right t.property.2.le, max_eq_right t.property.1.le])
      exact (memLp_congr_ae hEq).mp hm
    exact PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hPmem hξdotLp
  have hparts := integral_dual_pairing_time_ac_ibp hab hPAC hξAC hPd
    (fun t => hξder t.val ⟨t.property.1.le,t.property.2.le⟩)
    hdiξ hPξdot hξa hξb
  let f : PParabolic.Space n × ℝ → ℝ := fun y => u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y
  have hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
      (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a b))))
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    exact hu.integrable_mul
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 p.dual.q
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
  have hmap : MeasurePreserving (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := a) (T := b))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime a b).measurable, PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D a b⟩
  have hft : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => f (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := (hmap.integrable_comp hf.1).mpr hf
  have hPterm : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, P t.val (ξdot t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
    have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        P t.val (ξdot t.val) = ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      filter_upwards [hPeq, hrep, (ae_of_all _ hξdotScalar)] with t hPt hUt hξdt
      have hPt' := congrArg (fun L : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb => L (ξdot t.val)) hPt
      rw [PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply] at hPt'
      have hval : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (ξdot t.val)) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) :=
        (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (ξdot t.val)).trans hξdt
      have hinter : inner ℝ (U.interior t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (ξdot t.val)) hp)) =
          ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hUt,hval] with x hx hx'
        simp only [f, RCLike.inner_apply, conj_trivial]
        rw [hx,hx']
        ring
      exact hPt'.symm.trans hinter
    have hfub : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
      rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D a b f]
      simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using
        (integral_prod_symm (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => f (y.1,y.2.val)) hft)
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b :=
        integral_congr_ae hpoint
      _ = _ := hfub.symm
  have hparts' : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by
    calc
      _ = (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t (ξ t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, P t.val (ξdot t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
        rw [hdiEq, hPterm.symm]
      _ = 0 := hparts
  linarith

end Wiener.Evolution

namespace Wiener.Evolution
open Wiener.LocalEnergy.Weak Wiener.Replacement

/-- A full-energy solution of the original lifted equation yields the literal
weak solution on the open cylinder. The moving-test pairing supplies the time
term, while the same full-energy representative supplies the spatial flux. -/
private theorem IsFullEnergyWitness.toWeakSolutionOn_of_forcedEquation
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hDb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a b : ℝ}
    (hab : a < b) {U : PParabolic.FunctionSpaces.Evolution.HPath D a b}
    {z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD} {d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb}
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hDb hp U z d)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hD hDb hp (fun _ => 0) z d) :
    ∃ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ) := by
  obtain ⟨u,G,hE,hRaw,hrep⟩ := (Wiener.Evolution.IsFullEnergyWitness.exists_raw_energy_representative (h := h))
  have hrepU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ) :=
    hrep.mono (fun _ ht => ht.1)
  have hrepG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) :=
    hrep.mono (fun _ ht => ht.2.2)
  have hWeak : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u := by
    apply (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.weakSolution_iff_exists_raw_equation p (D ×ˢ Ioo a b) u).2
    refine ⟨G,hRaw,?_⟩
    intro φ
    obtain ⟨ψ,hψ,hscalar⟩ := exists_dirichlet_profile_of_compact_joint_test
      hn p hD hDb a b φ
    have hscalarAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (ψ t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t.val) :=
      ae_of_all _ hscalar
    have htime := HasDistributionalTimeDerivative.compact_joint_test_pairing
      hab h.2.2.2 h.2.1 u hE.value_memLp hrepU φ ψ hψ hscalarAE
    have hflux := SatisfiesForcedEquation.integrated_joint_test
      heq h.2.1 hE hrepG φ ψ hψ hscalarAE
    let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
    let : IsFiniteMeasure (volume.restrict D) :=
      isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure μ := inferInstanceAs
      (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
    let f : PParabolic.Space n × ℝ → ℝ := fun y => -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y
    let g : PParabolic.Space n × ℝ → ℝ := fun y =>
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)
    have hHolder : Real.HolderConjugate p.val p.conjugate :=
      Real.HolderConjugate.conjExponent p.one_lt
    let : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) := hHolder.ennrealOfReal
    have hf : Integrable f μ := by
      dsimp only [f,μ]
      exact (hE.value_memLp.neg).integrable_mul
        (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1
          (ENNReal.ofReal p.conjugate) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    have hg : Integrable g μ := by
      dsimp only [g,μ]
      exact PParabolic.Equation.Internal.integrable_pFlux_inner p hE.gradient_memLp
        (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    have hminus : (∫ y, f y ∂μ) =
        -(∫ y, u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y ∂μ) := by
      dsimp only [f]
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    have hsum : (∫ y, f y ∂μ) + (∫ y, g y ∂μ) = 0 := by
      rw [hminus, ← htime]
      exact hflux
    have hweakCylinder :
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂μ) = 0 := by
      have hpoint : (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) = f + g := by
        funext y
        rfl
      calc
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂μ) = ∫ y, f y + g y ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with y
          exact congrFun hpoint y
        _ = (∫ y, f y ∂μ) + (∫ y, g y ∂μ) := integral_add hf hg
        _ = 0 := hsum
    have hopen : (∫ y in D ×ˢ Ioo a b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂volume) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y ∂(volume.prod volume) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
        (fun hφy => hy (φ.property.2.2 hφy))
    rw [hopen, ← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u G φ.property.2.2]
    exact hweakCylinder
  exact ⟨u,G,hE,hWeak,hrepU⟩

end Wiener.Evolution


namespace Wiener.Comparison
open Wiener.BoundaryTrace Wiener.Evolution

/-- The spatial boundary trace of a smooth full profile plus a Dirichlet correction
is the literal smooth datum. -/
private theorem spatialTrace_smoothPlusDirichlet
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (G : PParabolic.Space n × ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    {a T : ℝ} (l : PParabolic.FunctionSpaces.Evolution.Time a T → PParabolic.Sobolev p ho)
    (t : PParabolic.FunctionSpaces.Evolution.Time a T)
    (hlv : ((l t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => G (x,t.val)))
    (w : PParabolic.FunctionSpaces.Evolution.Time a T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (s : PParabolic.FunctionSpaces.Evolution.Time a T → PParabolic.Sobolev p ho)
    (hs : s t = l t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t)) :
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (s t) : PParabolic.HilbertVec n → ℝ) =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D]
      fun ξ => G (ξ.toVec,t.val) := by
  obtain ⟨χ,hχ,hcχ,_,_,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    (hb.isCompact_closure) isOpen_univ (subset_univ (closure D))
  have hχc : ∀ x ∈ closure D, χ x = 1 := subset_of_mem_nhdsSet hχone
  let ψ : PParabolic.Space n → ℝ := fun x => χ x * G (x,t.val)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    exact hχ.mul (hG.comp (contDiff_id.prodMk contDiff_const))
  have hcψ : HasCompactSupport ψ := hcχ.mul_right
  have hclass : l t = PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p ho ψ hψ hcψ := by
    apply PParabolic.Sobolev.value_injective p ho
    apply Lp.ext
    filter_upwards [hlv, ae_restrict_mem ho.measurableSet,
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p ho ψ hψ hcψ).1] with x hx hxD hy
    have hχx := hχc x (subset_closure hxD)
    have hψx : ψ x = G (x,t.val) := by
      simp [ψ, hχx]
    exact hx.trans (hy.trans hψx).symm
  have hzero : PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t)) = 0 := by
    have hker : PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) ∈
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl).ker := by
      rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_ker hn p ho hb hl]
      change (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t)).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p ho
      exact (w t).toClass.property
    exact LinearMap.mem_ker.mp hker
  have htrace := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_globalSmoothClass hn p ho hb hl ψ hψ hcψ
  rw [hs, map_add, hzero, add_zero, hclass]
  filter_upwards [htrace, PParabolic.FunctionSpaces.Internal.BoundaryTrace.ae_mem_boundary D] with ξ hξ hξboundary
  obtain ⟨x,hx,rfl⟩ := hξboundary
  have hχx : χ (PParabolic.HilbertVec.ofVec x).toVec = 1 := by
    simpa using hχc x (frontier_subset_closure hx)
  exact hξ.trans (by simp only [ψ, hχx, one_mul])


end Wiener.Comparison

namespace PParabolic.FunctionSpaces.Internal.Evolution

theorem exists_supported_smooth_joint_section
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) {a b : ℝ}
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ D ×ˢ Ioo a b) :
    ∃ ψ : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb,
      (∀ t, (ψ t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => φ (x,t))) ∧
      (∀ t, (ψ t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => φ (x,t))) :=
  Wiener.Evolution.exists_supported_smooth_joint_section hn p hD hb φ hφ hcφ hφD

theorem AbsolutelyContinuousOnInterval.continuousLinearDual_apply
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} {F : ℝ → V →L[ℝ] ℝ} {v : ℝ → V}
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hv : AbsolutelyContinuousOnInterval v a b) :
    AbsolutelyContinuousOnInterval (fun t => F t (v t)) a b :=
  Wiener.Evolution.AbsolutelyContinuousOnInterval.continuousLinearDual_apply hF hv

theorem integral_dual_pairing_time_ac_ibp
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a b : ℝ} (hab : a < b)
    {P : ℝ → V →L[ℝ] ℝ} {d : PParabolic.FunctionSpaces.Evolution.Time a b → V →L[ℝ] ℝ}
    {ψ ψdot : ℝ → V}
    (hP : AbsolutelyContinuousOnInterval P a b)
    (hψ : AbsolutelyContinuousOnInterval ψ a b)
    (hPd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, HasDerivAt P (d t) t.val)
    (hψd : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, HasDerivAt ψ (ψdot t.val) t.val)
    (hdi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => d t (ψ t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hPψd : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => P t.val (ψdot t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hψa : ψ a = 0) (hψb : ψ b = 0) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t (ψ t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, P t.val (ψdot t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = 0 :=
  Wiener.Evolution.integral_dual_pairing_time_ac_ibp hab hP hψ hPd hψd hdi hPψd hψa hψb

theorem memLp_parametric_hasDerivAt
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} [IsFiniteMeasure μ] (p : PParabolic.Exponent)
    (g dg : ℝ → α → E)
    (hg : ∀ s, MemLp (g s) p.q μ)
    (hdg : ∀ s, MemLp (dg s) p.q μ)
    (hpoint : ∀ x s, HasDerivAt (fun r => g r x) (dg s x) s)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ s x, ‖dg s x‖ ≤ C) (t : ℝ) :
    HasDerivAt (fun s => (hg s).toLp (g s)) ((hdg t).toLp (dg t)) t :=
  Wiener.Evolution.memLp_parametric_hasDerivAt p g dg hg hdg hpoint C hC hbound t

theorem compact_joint_test_slice_gradient_hasDerivAt
    {n : ℕ} {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x : PParabolic.Space n) (t : ℝ) :
    HasDerivAt
      (fun s => PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,s)) x)
      (PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y,t)) x) t :=
  Wiener.Evolution.compact_joint_test_slice_gradient_hasDerivAt hφ x t

theorem compact_joint_test_C1_dirichlet_profile
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D} {a b : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a b))
    (ξ : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb)
    (hξ : ∀ t : ℝ,
      (ξ t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t)) :
    ∃ ξdot : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb,
      AbsolutelyContinuousOnInterval ξ a b ∧
      (∀ t ∈ Icc a b, HasDerivAt ξ (ξdot t) t) ∧
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ξ t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ξdot t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
        (ξdot t.val).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val)) :=
  Wiener.Evolution.compact_joint_test_C1_dirichlet_profile φ ξ hξ

end PParabolic.FunctionSpaces.Internal.Evolution

namespace Wiener.Replacement
open Wiener.BoundaryTrace Wiener.Evolution

private theorem zero_full_energy_witness
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {a T : ℝ} :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp (0 : PParabolic.FunctionSpaces.Evolution.HPath D a T)
      (fun _ => (0 : PParabolic.Sobolev p ho)) (fun _ => 0) := by
  refine ⟨memLp_const _, memLp_const _, ?_, ?_⟩
  · apply Eventually.of_forall
    intro t
    filter_upwards [Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hy
    simp [PParabolic.FunctionSpaces.Evolution.HPath.interior]
  · intro v φ hφ hc hs
    simp [PParabolic.FunctionSpaces.Evolution.HPath.interior]

private theorem smoothLifting_traceNorm_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    {a T : ℝ} (hbt : a < T) (F : PParabolic.Existence.Replacement.SmoothLifting D a T)
    (U L : PParabolic.FunctionSpaces.Evolution.HPath D a T) (hUinit : U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = L (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a T, (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => F.toFun (x,t.val)))
    (l s : PParabolic.FunctionSpaces.Evolution.Time a T → PParabolic.Sobolev p ho)
    (hsMem : MemLp s p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a T))
    (w : PParabolic.FunctionSpaces.Evolution.Time a T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hlval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      ((l t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => F.toFun (x,t.val)))
    (hsplit : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      s t = l t + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t)) :
    ∃ M : ℝ, 0 ≤ M ∧
      PParabolic.Equation.Internal.Replacement.parabolicTraceNorm hn p D ho hb hl a T s (fun _ => 0)
        (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) 0 ≤ ENNReal.ofReal M := by
  obtain ⟨G,hG,hcG,hGEq⟩ := PParabolic.Existence.Internal.Replacement.exists_compact_smooth_lifting_extension hb F
  obtain ⟨C,hC⟩ := hG.continuous.bounded_above_of_compact_support hcG
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGbound : ∀ z, |G z| ≤ M := by
    intro z
    rw [← Real.norm_eq_abs]
    exact (hC z).trans (le_max_left _ _)
  have hlvalG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      ((l t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => G (x,t.val)) := by
    filter_upwards [hlval] with t hlt
    filter_upwards [hlt,ae_restrict_mem ho.measurableSet] with x hltx hx
    have heq := (hGEq (x,t.val)
      ⟨subset_closure hx,⟨t.property.1.le,t.property.2.le⟩⟩).eq_of_nhds
    exact hltx.trans heq.symm
  have htraceG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T,
      (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (s t) : PParabolic.HilbertVec n → ℝ) =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D]
        (fun ξ => G (ξ.toVec,t.val)) := by
    filter_upwards [hlvalG,hsplit] with t hval hsum
    exact Wiener.Comparison.spatialTrace_smoothPlusDirichlet hn p D ho hb hl G hG l t
      hval w s hsum
  have htraceBound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a T, ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      |PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (s t) ξ| ≤ M := by
    filter_upwards [htraceG] with t htg
    filter_upwards [htg,PParabolic.FunctionSpaces.Internal.BoundaryTrace.ae_mem_boundary D] with ξ hξ hboundary
    obtain ⟨x,hx,rfl⟩ := hboundary
    have hbnd := hGbound (x,t.val)
    have hξ' : PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (s t) (PParabolic.HilbertVec.ofVec x) = G (x,t.val) := by
      simpa using hξ
    simpa [hξ'] using hbnd
  have hinitBound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      |U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x| ≤ M := by
    have hL0 := hL (PParabolic.FunctionSpaces.Evolution.initialTime hbt)
    have hF0 (x : PParabolic.Space n) (hx : x ∈ D) :
        |F.toFun (x,a)| ≤ M := by
      have heq := (hGEq (x,a) ⟨subset_closure hx,⟨le_rfl,hbt.le⟩⟩).eq_of_nhds
      rw [← heq]
      exact hGbound (x,a)
    filter_upwards [hL0,ae_restrict_mem ho.measurableSet] with x hLx hx
    have hUeq : U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x = F.toFun (x,a) := by
      have hU := congrArg (fun q : PParabolic.FunctionSpaces.ValueLp D => q x) hUinit
      have hLx' : L (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x = F.toFun (x,a) := by
        simpa using hLx
      exact hU.trans hLx'
    simpa [hUeq] using hF0 x hx
  have htraceN := PParabolic.Equation.Internal.Replacement.parabolicTraceNorm_eq_sInf_bounds hn p D ho hb hl a T s
    (fun _ => (0 : PParabolic.Sobolev p ho)) hsMem (memLp_const _)
    (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) 0
  rw [htraceN]
  refine ⟨M,hM,?_⟩
  apply sInf_le
  refine ⟨M,hM,rfl,?_,?_⟩
  have htrace0 : PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (0 : PParabolic.Sobolev p ho) =
      (0 : Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)) := map_zero _
  · filter_upwards [htraceBound] with t ht
    have hzero : ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (0 : PParabolic.Sobolev p ho) : PParabolic.HilbertVec n → ℝ) ξ = 0 := by
      rw [htrace0]
      exact Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)
    filter_upwards [ht, hzero] with ξ hξ hz
    rw [hz, sub_zero]
    exact hξ
  · filter_upwards [hinitBound, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx h0
    have h0val : ((0 : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x = 0 := by simpa using h0
    rw [h0val, sub_zero]
    exact hx

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution Wiener.LocalEnergy.Weak

/-- The lifted full-energy solution has a uniform spatial essential bound at
almost every time, obtained from its literal smooth lateral trace. -/
private theorem smoothLifting_weakSolution_sliceBound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (_hDc : IsConnected D)
    (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (b+δ)) :
    ∃ (hext : a < b+δ) (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
      (W : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ)) (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ),
      PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p ho hb he hext F 0 W ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (b+δ) u G ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) u ∧
      0 ≤ M ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (b+δ), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        |u (x,t.val)| ≤ M) ∧
      ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b+δ), |u z| ≤ M := by
  have hn0 : 0 < (n:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hfrac : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have he : 2*(n:ℝ)/((n:ℝ)+2) < p.val := lt_trans hfrac hp
  have hpRange :
      (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := by
    rcases lt_or_gt_of_ne hp2 with hpSmall | hpLarge
    · exact Or.inl ⟨hp,hpSmall⟩
    · exact Or.inr hpLarge
  have hext : a < b+δ := by linarith
  obtain ⟨W,hW,_huniq,hdata⟩ := PParabolic.Existence.Internal.Replacement.exists_unique_smooth_lifted_solution n hn p
    hpRange D ho hb hl he a (b+δ) hext F 0
  rcases hdata with ⟨L,U,l,s,w,d, hL, hUL, hUinit, _hlMem, hsMem,
    hwMem, hdMem, hrep, hder, hflux⟩
  have hUinitL : U (PParabolic.FunctionSpaces.Evolution.initialTime hext) = L (PParabolic.FunctionSpaces.Evolution.initialTime hext) := by
    simpa using hUinit
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb he U s d := by
    refine ⟨hsMem,hdMem,?_,?_⟩
    · exact hrep.mono (fun _ ht => ht.2.2.2.2)
    · exact hder
  have hforce : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb he (fun _ => 0) s d := by
    filter_upwards [hflux] with t ht
    intro v
    simpa using (ht v).2
  obtain ⟨u,G,hEnergy,hWeak,hrepU⟩ :=
    Wiener.Evolution.IsFullEnergyWitness.toWeakSolutionOn_of_forcedEquation hext hfull hforce
  obtain ⟨M,hM,htrace⟩ := smoothLifting_traceNorm_bound hn p ho hb hl hext F
    U L hUinitL hL l s hsMem w
    (hrep.mono (fun _ ht => ht.2.1))
    (hrep.mono (fun _ ht => ht.2.2.2.1))
  have hzero := zero_full_energy_witness (hn := hn) (p := p) (D := D)
    (ho := ho) (hb := hb) (hp := he) (a := a) (T := b+δ)
  have hzeroForce : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb he (b := a) (T := b+δ)
      (fun _ => 0) (fun _ => (0 : PParabolic.Sobolev p ho)) (fun _ => 0) := by
    filter_upwards [ae_of_all (PParabolic.FunctionSpaces.Evolution.timeMeasure a (b+δ)) (fun _ => True.intro)] with t _
    intro v
    change (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) v +
      ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D =
      ∫ x, (0 : ℝ) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) x ∂PParabolic.FunctionSpaces.spatialMeasure D
    have hz : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = 0 :=
      Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)
    have hflux0 : (fun x => inner ℝ
        (PParabolic.Equation.pFlux p ((0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x))
        (v.gradientLp x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => 0) := by
      filter_upwards [hz] with x hx
      rw [hx]
      simp
    rw [integral_congr_ae hflux0]
    simp
  have hcontract := PParabolic.Equation.Internal.Replacement.full_energy_boundary_norm_contraction hn p D ho hb hl he
    a (b+δ) hext U 0 s (fun _ => (0 : PParabolic.Sobolev p ho)) d (fun _ => 0)
    hfull hzero hforce hzeroForce
  have hboundU : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (b+δ),
      eLpNorm (fun x => U.interior t x) ⊤ (PParabolic.FunctionSpaces.spatialMeasure D) ≤ ENNReal.ofReal M := by
    intro t
    have hc0 := hcontract.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hz : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ((0 : PParabolic.FunctionSpaces.ValueLp D) x) = 0 :=
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
    have heq : (fun x => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x -
        ((0 : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.FunctionSpaces.ValueLp D) x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) := by
      filter_upwards [hz] with x hx
      change U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x - (0 : PParabolic.FunctionSpaces.ValueLp D) x = U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x
      rw [hx]
      simp
    rw [eLpNorm_congr_ae heq] at hc0
    have hc := hc0.trans htrace
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hc
  have hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (b+δ),
      eLpNorm (fun x => u (x,t.val)) ⊤ (PParabolic.FunctionSpaces.spatialMeasure D) ≤ ENNReal.ofReal M := by
    filter_upwards [hrepU] with t ht
    rw [eLpNorm_congr_ae ht]
    exact hboundU t
  have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (b+δ), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      |u (x,t.val)| ≤ M := by
    filter_upwards [hbound] with t ht
    have htmeas := aestronglyMeasurable_of_eLpNorm_lt_top (ht.trans_lt ENNReal.ofReal_lt_top)
    rw [eLpNorm_exponent_top htmeas] at ht
    filter_upwards [ae_le_eLpNormEssSup (f := fun x => u (x,t.val))
      (μ := PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    have hx' : ENNReal.ofReal |u (x,t.val)| ≤ eLpNormEssSup
        (fun x => u (x,t.val)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
      simpa only [Real.enorm_eq_ofReal_abs] using hx
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp (hx'.trans ht)
  let U1 : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (b+δ) → ℝ := fun y => u (y.1,y.2.val)
  have hU1mem : MemLp U1 p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (b+δ)) := by
    change MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (b+δ) => u (y.1,y.2.val))
      p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (b+δ))
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 hEnergy.value_memLp
  have hzeroSlice (t : PParabolic.FunctionSpaces.Evolution.Time a (b+δ)) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (fun _ : PParabolic.Space n => (0:ℝ)) x = (PParabolic.FunctionSpaces.Evolution.HPath.interior (0 : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ)) t) x := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hx.symm
  have hrepJoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (b+δ), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      U1 (x,t) = (U.interior t) x ∧
        (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (b+δ) => (0:ℝ)) (x,t) =
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (0 : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ)) t) x := by
    filter_upwards [hrepU] with t ht
    filter_upwards [ht,hzeroSlice t] with x hx hz
    exact ⟨hx,hz⟩
  have hnorm0 := hcontract.2 U1 (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (b+δ) => (0:ℝ))
    hU1mem.aestronglyMeasurable aestronglyMeasurable_const hrepJoint
  have hnorm : eLpNorm U1 ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (b+δ)) ≤ ENNReal.ofReal M := by
    have h := hnorm0.trans htrace
    simpa only [Pi.zero_apply, sub_zero] using h
  have hjoint : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (b+δ), |U1 y| ≤ M := by
    rw [eLpNorm_exponent_top hU1mem.aestronglyMeasurable] at hnorm
    filter_upwards [ae_le_eLpNormEssSup (f := U1)
      (μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (b+δ))] with y hy
    have hy' : ENNReal.ofReal |U1 y| ≤
        eLpNormEssSup U1 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (b+δ)) := by
      simpa only [Real.enorm_eq_ofReal_abs] using hy
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp (hy'.trans hnorm)
  have hraw : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b+δ), |u z| ≤ M := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (D := D) (b := a) (T := b+δ)
      (P := fun z => |u z| ≤ M)).mp
    simpa only [U1] using hjoint
  exact ⟨hext,he,W,u,G,M,hW,hEnergy,hWeak,hM,hpoint,hraw⟩

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution Wiener.LocalEnergy.Weak

/-- Given a smooth lifting `F`, its weak full-energy representative has a
bounded regular representative. -/
private theorem smoothLifting_has_bounded_regular_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hDc : IsConnected D)
    (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (b+δ)) :
    ∃ (hext : a < b+δ) (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
      (W : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ)) (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ)
      (v : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p ho hb he hext F 0 W ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (b+δ) u G ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) u ∧
      0 ≤ M ∧
      v =ᵐ[volume.restrict (D ×ˢ Ioo a (b+δ))] u ∧
      PParabolic.IsPParabolic p (D ×ˢ Ioo a (b+δ)) v := by
  obtain ⟨hext,he,W,u,G,M,hW,hEnergy,hWeak,hM,_hpoint,hraw⟩ :=
    smoothLifting_weakSolution_sliceBound hn p hp hp2 ho hDc hb hl a b δ hab hδ F
  have hmeasure : volume.restrict (D ×ˢ Ioo a (b+δ)) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b+δ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rfl
  have hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a (b+δ)), |u z| ≤ M := by
    rw [hmeasure]
    exact hraw
  have hpRange :
      (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := by
    rcases lt_or_gt_of_ne hp2 with hpSmall | hpLarge
    · exact Or.inl ⟨hp,hpSmall⟩
    · exact Or.inr hpLarge
  have hopen : IsOpen (D ×ˢ Ioo a (b+δ)) := ho.prod isOpen_Ioo
  obtain ⟨v,hvAE,hvParabolic⟩ :=
    (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p hpRange).1
      (D ×ˢ Ioo a (b+δ)) hopen u hWeak M hM hbound
  exact ⟨hext,he,W,u,G,M,v,hW,hEnergy,hWeak,hM,hvAE,hvParabolic⟩

end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution Wiener.LocalEnergy.Weak

/-- On any compact subset of the enlarged open cylinder, the representative is
continuous and has a quantitative local modulus. -/
private theorem smoothLifting_compact_local_modulus
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hDc : IsConnected D)
    (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (b+δ))
    (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E)
    (hEU : E ⊆ D ×ˢ Ioo a (b+δ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (hext : a < b+δ) (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
      (W : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ)) (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M η : ℝ)
      (v : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p ho hb he hext F 0 W ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (b+δ) u G ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) u ∧
      0 ≤ M ∧ 0 < η ∧
      v =ᵐ[volume.restrict (D ×ˢ Ioo a (b+δ))] u ∧
      PParabolic.IsPParabolic p (D ×ˢ Ioo a (b+δ)) v ∧
      ∀ x ∈ E, ∀ y ∈ E, dist x y < η → |v x-v y| < ε := by
  obtain ⟨hext,he,W,u,G,M,hW,hEnergy,hWeak,hM,_hpoint,hraw⟩ :=
    smoothLifting_weakSolution_sliceBound hn p hp hp2 ho hDc hb hl a b δ hab hδ F
  have hmeasure : volume.restrict (D ×ˢ Ioo a (b+δ)) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b+δ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rfl
  have hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a (b+δ)), |u z| ≤ M := by
    rw [hmeasure]
    exact hraw
  have hpRange :
      (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := by
    rcases lt_or_gt_of_ne hp2 with hpSmall | hpLarge
    · exact Or.inl ⟨hp,hpSmall⟩
    · exact Or.inr hpLarge
  have hopen : IsOpen (D ×ˢ Ioo a (b+δ)) := ho.prod isOpen_Ioo
  obtain ⟨η,hη,hmodulus⟩ :=
    (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p hpRange).2.1
      (D ×ˢ Ioo a (b+δ)) hopen E hE hEU M hM ε hε
  obtain ⟨v,hvAE,hvParabolic,hvMod⟩ := hmodulus u hWeak hbound
  exact ⟨hext,he,W,u,G,M,η,v,hW,hEnergy,hWeak,hM,hη,hvAE,hvParabolic,hvMod⟩

end Wiener.Replacement

namespace Wiener.Evolution
open Wiener.BoundaryTrace

/-- Boundary order and the actual source difference inequality imply order
at every closed time. The admissible positive part is built from its trace. -/
private theorem source_path_comparison_of_boundary_order
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    {b T : ℝ} (hbt : b < T) (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (U V : PParabolic.FunctionSpaces.Evolution.HPath D b T) (u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (ut vt F : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hut : MemLp ut p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hvt : MemLp vt p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hU : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (u τ).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior U τ : PParabolic.Space n → ℝ))
    (hV : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (v τ).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior V τ : PParabolic.Space n → ℝ))
    (hweakU : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J U ut)
    (hweakV : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J V vt)
    (hineq : PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality u v ut vt F)
    (hFnonpos : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.scalarLp x) → F τ z ≤ 0)
    (htrace : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (u τ) ξ ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (v τ) ξ)
    (hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ V (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U t x ≤ V t x := by
  obtain ⟨w, hw, hchar, _⟩ :=
    PParabolic.Equation.Internal.Replacement.exists_ordered_trace_positivePart_profile hn p D ho hb hl b T 0
      u v hu hv (by simpa only [add_zero] using htrace)
  have hvalue : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (w τ).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => max ((u τ).val.fst x-(v τ).val.fst x) 0 := by
    filter_upwards [hchar] with τ hτ
    filter_upwards [hτ] with x hx
    simpa only [sub_zero] using hx.1
  intro t
  exact (PParabolic.Equation.Internal.Evolution.external_positive_part_order hl hbt J U V u v ut vt F w hu hv hut hvt hF hw
    hU hV hweakU hweakV hvalue hineq hFnonpos hinit t).2

end Wiener.Evolution

namespace Wiener.Evolution

/-- A full-energy distributional derivative is a source derivative for the
literal Dirichlet-to-value inclusion. -/
private theorem HasDistributionalTimeDerivative.toHasSourceTimeDerivative
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val}
    {a b : ℝ} {U : PParabolic.FunctionSpaces.Evolution.HPath D a b} {d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb)
    (hJ : ∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      J.toValue z = PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp z)
    (h : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J U d := by
  intro z φ hφ hc hs
  rw [hJ z]
  exact h z φ hφ hc hs

end Wiener.Evolution


namespace Wiener.LocalEnergy.Weak

/-- The supersolution sign uses any full energy gradient of the same value.
The coherent-gradient uniqueness theorem identifies the literal weak integrals. -/
private theorem IsWeakSupersolutionOn.weakIntegral_nonneg_of_full_energy
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) u)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a b)) (hφ : ∀ z, 0 ≤ φ.val z) :
    0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
  obtain ⟨H,hH,hpos⟩ := h.2
  obtain ⟨K,_hKm,_hKE,_hKI,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p (hD.prod isOpen_Ioo) u h.1
  have hG := (Wiener.LocalEnergy.Weak.HasEnergyOn.toRawOpen (h := hE)).coherent
  have hKH := ((huniq H hH.1 hH.2).2 φ.val φ.property.1
    φ.property.2.1 φ.property.2.2).2.2
  have hKG := ((huniq G hG.1 hG.2).2 φ.val φ.property.1
    φ.property.2.1 φ.property.2.2).2.2
  have heq : (∫ z in D ×ˢ Ioo a b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val z) =
      ∫ z in D ×ˢ Ioo a b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := hKH.symm.trans hKG
  have hp := hpos φ hφ
  rw [heq] at hp
  have hm : (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo a b) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rfl
  rw [hm] at hp
  exact hp

end Wiener.LocalEnergy.Weak

namespace Wiener.Evolution
open LocalEnergy.Weak

/-- The literal joint flux difference is the difference of the two physical
flux integrals, using the same full-energy gradient representatives. -/
private theorem compact_joint_profile_flux_difference
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {hD : IsOpen D}
    (hb : Bornology.IsBounded D)
    {a b : ℝ} {u v : PParabolic.Space n × ℝ → ℝ}
    {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {s r : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hF : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v H)
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((s t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (hH : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => H (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((r t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a b)) :
    (∫ t, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((s t).val.snd x)-PParabolic.Equation.pFlux p ((r t).val.snd x))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) -
    (∫ z, inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a b))))
  let f : PParabolic.Space n × ℝ → ℝ := fun z =>
    inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
  let g : PParabolic.Space n × ℝ → ℝ := fun z =>
    inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
  have hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hE.gradient_memLp
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q _)
  have hg : Integrable g (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hF.gradient_memLp
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q _)
  have hmap : MeasurePreserving (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := a) (T := b))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime a b).measurable, PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D a b⟩
  have hfg : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => f (y.1,y.2.val)-g (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := (hmap.integrable_comp (hf.sub hg).1).mpr (hf.sub hg)
  calc
    _ = ∫ t, ∫ x, f (x,t.val)-g (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
      apply integral_congr_ae
      filter_upwards [hG,hH] with t hGt hHt
      apply integral_congr_ae
      filter_upwards [hGt,hHt] with x hGx hHx
      simp only [f,g,hGx,hHx,inner_sub_left]
    _ = ∫ y, f y-g y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
      rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D a b (fun y => f y-g y)]
      exact (integral_prod_symm _ hfg).symm
    _ = _ := integral_sub hf hg

/-- The homogeneous lifted equation and an actual energy supersolution give
exactly the original compact joint difference inequality. -/
private theorem compact_difference_inequality_of_full_energy_supersolution
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a b : ℝ} (hab : a < b)
    {s r : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD}
    {du dv : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb}
    {V : PParabolic.FunctionSpaces.Evolution.HPath D a b} {u v : PParabolic.Space n × ℝ → ℝ}
    {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hD hb hp (fun _ => 0) s du)
    (hdu : MemLp du p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hdv : MemLp dv p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hVder : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hb hp V dv)
    (hEu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hEv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v H)
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((s t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (hH : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => H (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((r t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (hVval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (V.interior t : PParabolic.Space n → ℝ))
    (hSuper : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) v) :
    PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality s r du dv (fun _ => 0) := by
  intro φ hφ hc hs hpos ψ hψ hscalar
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a b))))
  let Φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a b) := ⟨φ,hφ,hc,hs⟩
  have hUeq := Replacement.SatisfiesForcedEquation.integrated_joint_test
    heq hdu hEu hG Φ ψ hψ hscalar
  have hVtime := (Wiener.Evolution.HasDistributionalTimeDerivative.compact_joint_test_pairing (h := hVder) hab hdv v hEv.value_memLp
    hVval Φ ψ hψ hscalar)
  have hVsign := (Wiener.LocalEnergy.Weak.IsWeakSupersolutionOn.weakIntegral_nonneg_of_full_energy (h := hSuper) hD hEv Φ hpos)
  let f : PParabolic.Space n × ℝ → ℝ := fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z
  let g : PParabolic.Space n × ℝ → ℝ := fun z => inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z)
  let _ := p.holder_conjugate
  have hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    hEv.value_memLp.neg.integrable_mul
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hφ hc p.dual.q _)
  have hg : Integrable g (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hEv.gradient_memLp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hφ hc p.q _)
  have hminus : (∫ z, f z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
      -(∫ z, v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp only [f]
    ring
  have hVineq : 0 ≤ (∫ t, dv t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      ∫ z, inner ℝ (PParabolic.Equation.pFlux p (H z)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
    change 0 ≤ ∫ z, f z+g z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b at hVsign
    rw [integral_add hf hg, hminus, ← hVtime] at hVsign
    exact hVsign
  have hdiff := compact_joint_profile_flux_difference hb hEu hEv hG hH Φ
  have hiu := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hdu hψ
  have hiv := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hdv hψ
  have hd : (∫ t, (du t-dv t) (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      (∫ t, du t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)-(∫ t, dv t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    change (∫ t, du t (ψ t)-dv t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = _
    exact integral_sub hiu hiv
  rw [hd,hdiff]
  simp only [zero_apply,integral_zero]
  dsimp only [Φ] at hUeq
  linarith only [hUeq,hVineq]

end Wiener.Evolution

namespace Wiener.Evolution

/-- A fixed spatial H value plus an absolutely continuous scalar multiple of
another H value has the literal canonical dual time derivative. -/
private theorem exists_scalar_offset_path_with_distributional_derivative
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {a b : ℝ} (hab : a < b)
    (q e : PParabolic.FunctionSpaces.ValueLp D) (k dk : ℝ → ℝ) (hkc : Continuous k)
    (hk : AbsolutelyContinuousOnInterval k a b)
    (hkd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, HasDerivAt k (dk t.val) t.val) :
    ∃ V : PParabolic.FunctionSpaces.Evolution.HPath D a b,
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, V t = q+k t.val • e) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hb hp V
        (fun t => dk t.val • PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual hp e) := by
  let V : PParabolic.FunctionSpaces.Evolution.HPath D a b := ⟨fun t => q+k t.val • e,
    continuous_const.add ((hkc.comp continuous_subtype_val).smul continuous_const)⟩
  refine ⟨V,fun _ => rfl,?_⟩
  intro z φ hφ _hc hs
  let C : ℝ := inner ℝ q (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp z)
  let E : ℝ := inner ℝ e (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp z)
  let f : ℝ → ℝ := fun t => C+k t*E
  have hconst (c : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) a b :=
    (contDiff_const : ContDiff ℝ (1 : ℕ∞) (fun _ : ℝ => c)).contDiffOn.absolutelyContinuousOnInterval
  have hfac : AbsolutelyContinuousOnInterval f a b := (hconst C).add (hk.mul (hconst E))
  have hφac : AbsolutelyContinuousOnInterval φ a b :=
    (hφ.of_le (by norm_num)).contDiffOn.absolutelyContinuousOnInterval
  have hfa : φ a = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ha
    exact (lt_irrefl a) (hs ha).1
  have hfb : φ b = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hb'
    exact (lt_irrefl b) (hs hb').2
  have hparts := hfac.integral_mul_deriv_eq_deriv_mul hφac
  rw [hfa,hfb,mul_zero,mul_zero,sub_self,zero_sub] at hparts
  have hd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, deriv f t.val = dk t.val*E := by
    filter_upwards [hkd] with t ht
    exact ((ht.mul_const E).const_add C).deriv
  have hi (w : ℝ → ℝ) :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, w t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = ∫ x in a..b, w x := by
    rw [timeMeasure_integral_comp w, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le]
  change (∫ t, inner ℝ (q+k t.val • e) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp z) *
      deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) = _
  simp_rw [inner_add_left,real_inner_smul_left,smul_apply,
    smul_eq_mul,PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply]
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, f t.val * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (dk t.val*E)*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)
  calc
    _ = ∫ x in a..b, f x*deriv φ x := hi _
    _ = -(∫ x in a..b, deriv f x*φ x) := hparts
    _ = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, deriv f t.val*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
      congrArg Neg.neg (hi _).symm
    _ = _ := congrArg Neg.neg (integral_congr_ae (hd.mono fun t ht => congrArg (fun x : ℝ => x*φ t.val) ht))

end Wiener.Evolution

namespace Wiener.Evolution

/-- The absolute-value time factor is AC and has the two literal slopes away
from its single null exceptional time. -/
theorem _root_.PParabolic.Dirichlet.Internal.Evolution.absolute_time_factor_ac_derivative (c L t0 a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t : ℝ => c+L*|t-t0|) a b ∧
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, HasDerivAt (fun s : ℝ => c+L*|s-t0|)
      (if t.val < t0 then -L else L) t.val) := by
  have hLip : LipschitzWith ⟨|L|,abs_nonneg L⟩ (fun t : ℝ => c+L*|t-t0|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, show (c+L*|x-t0|)-(c+L*|y-t0|) =
      L*(|x-t0|-|y-t0|) by ring,abs_mul]
    calc
      _ ≤ |L| * |(x-t0)-(y-t0)| := mul_le_mul_of_nonneg_left
        (abs_abs_sub_abs_le_abs_sub (x-t0) (y-t0)) (abs_nonneg L)
      _ = _ := by
        simp only [sub_sub_sub_cancel_right,Real.dist_eq]
        rfl
  refine ⟨hLip.lipschitzOnWith.absolutelyContinuousOnInterval,?_⟩
  apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := a) (T := b)
    (P := fun t => HasDerivAt (fun s : ℝ => c+L*|s-t0|)
      (if t < t0 then -L else L) t)).mpr
  filter_upwards [(volume.restrict (Ioo a b)).ae_ne t0] with t ht
  by_cases hlt : t < t0
  · rw [if_pos hlt]
    have hd : HasDerivAt (fun s : ℝ => c+L*(t0-s)) (-L) t := by
      simpa only [Pi.sub_apply,id_eq,zero_sub,mul_neg,mul_one] using
        (((hasDerivAt_const t t0).sub (hasDerivAt_id t)).const_mul L).const_add c
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hlt] with s hs
    rw [abs_of_neg (sub_neg.mpr hs)]
    ring
  · rw [if_neg hlt]
    have hgt : t0 < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm ht)
    have hd : HasDerivAt (fun s : ℝ => c+L*(s-t0)) L t := by
      simpa only [id_eq,mul_one] using
        (((hasDerivAt_id t).sub_const t0).const_mul L).const_add c
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hgt] with s hs
    rw [abs_of_pos (sub_pos.mpr hs)]

end Wiener.Evolution

namespace Wiener.Evolution

/-- The full two-sided time barrier has a continuous H path and its actual
Bochner dual derivative; no atom is inserted at the kink. -/
private theorem exists_absolute_time_offset_path
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {a b : ℝ} (hab : a < b)
    (q e : PParabolic.FunctionSpaces.ValueLp D) (c L t0 : ℝ) :
    ∃ (V : PParabolic.FunctionSpaces.Evolution.HPath D a b) (d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, V t = q+(c+L*|t.val-t0|) • e) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hb hp V d ∧
      MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  obtain ⟨hk,hkd⟩ := PParabolic.Dirichlet.Internal.Evolution.absolute_time_factor_ac_derivative c L t0 a b
  have hkc : Continuous (fun t : ℝ => c+L*|t-t0|) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const).abs)
  obtain ⟨V,hV,hder⟩ := exists_scalar_offset_path_with_distributional_derivative
    (hn := hn) (p := p) (D := D) (hD := hD) (hb := hb) hp hab q e
    (fun t : ℝ => c+L*|t-t0|) (fun t : ℝ => if t < t0 then -L else L)
    hkc hk hkd
  let I : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb :=
    PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (p := p) (ho := hD) (hb := hb) hp e
  have hs : MeasurableSet {t : PParabolic.FunctionSpaces.Evolution.Time a b | t.val < t0} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  let d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb :=
    fun t => if t.val < t0 then -L • I else L • I
  have hdsm : StronglyMeasurable d :=
    StronglyMeasurable.ite hs stronglyMeasurable_const stronglyMeasurable_const
  have hmem : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    apply MemLp.of_bound hdsm.aestronglyMeasurable (|L| * ‖I‖)
    apply Eventually.of_forall
    intro t
    by_cases ht : t.val < t0
    · simp only [d,if_pos ht,norm_smul,Real.norm_eq_abs,abs_neg,le_refl]
    · simp only [d,if_neg ht,norm_smul,Real.norm_eq_abs,le_refl]
  refine ⟨V,d,hV,?_,hmem⟩
  have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => (if t.val < t0 then -L else L) • I) = d := by
    funext t
    by_cases ht : t.val < t0
    · simp only [d,if_pos ht]
    · simp only [d,if_neg ht]
  rw [← heq]
  exact hder

end Wiener.Evolution

namespace Wiener.Comparison
open Wiener.BoundaryTrace Wiener.Replacement.Order

/-- Continuous nonpositive boundary values force the genuine spatial trace to
be nonpositive. The zero-trace positive part is obtained by smooth density. -/
private theorem spatialTrace_nonpos_of_continuous_boundary
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (z : PParabolic.Sobolev p hD) (w : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hz : (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toFun)
    (hwc : ContinuousOn w.toFun (closure D)) (hwb : ∀ x ∈ frontier D, w x ≤ 0) :
    ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D, PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl z ξ ≤ 0 := by
  obtain ⟨v,hv,_hvg⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_w10p_positivePart_of_continuous_boundary_nonpos p hD hb w hwc hwb
  let P := PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass z
  have hPv : (P.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.toFun := by
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae z,hz] with x hPx hzx
    rw [hPx,hzx]
    exact (congrFun hv x).symm
  have hPzero : PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl P = 0 := by
    apply LinearMap.mem_ker.mp
    rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_ker hn p hD hb hl]
    exact PParabolic.Existence.Internal.Replacement.Order.isZeroTracePair_of_w10p_value P v hPv
  have hnonneg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (P-z).val.fst x := by
    filter_upwards [Lp.coeFn_sub P.val.fst z.val.fst,PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae z]
      with x hs hpz
    change 0 ≤ (P.val.fst-z.val.fst) x
    rw [hs,Pi.sub_apply,hpz]
    exact sub_nonneg.mpr (le_max_left _ _)
  have ht := PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_nonneg hn p hD hb hl (P-z) hnonneg
  rw [map_sub,hPzero] at ht
  filter_upwards [ht,Lp.coeFn_sub (0 : Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D))
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl z),Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)]
    with ξ hξ hs hz0
  rw [hs,Pi.sub_apply,hz0] at hξ
  simp only [Pi.zero_apply] at hξ
  linarith only [hξ]

end Wiener.Comparison

namespace Wiener.Evolution
open LocalEnergy.Weak Wiener.BoundaryTrace

/-- Source comparison against an energy supersolution, with the compact joint
inequality derived from the original PDEs rather than assumed. -/
private theorem full_energy_solution_le_energy_supersolution
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D} (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a b : ℝ} (hab : a < b)
    {U V : PParabolic.FunctionSpaces.Evolution.HPath D a b} {s r : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD}
    {du dv : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb}
    (hU : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hb hp U s du)
    (hV : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hb hp V r dv)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hD hb hp (fun _ => 0) s du)
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hEu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (hEv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v H)
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((s t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (hH : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => H (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((r t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (hVval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (V.interior t : PParabolic.Space n → ℝ))
    (hSuper : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) v)
    (htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl (s t) ξ ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl (r t) ξ)
    (hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U (PParabolic.FunctionSpaces.Evolution.initialTime hab) x ≤ V (PParabolic.FunctionSpaces.Evolution.initialTime hab) x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U t x ≤ V t x := by
  let J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p hD hb :=
    ⟨PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp,fun z => PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp z⟩
  have hweakU := (Wiener.Evolution.HasDistributionalTimeDerivative.toHasSourceTimeDerivative (h := hU.2.2.2) J (fun _ => rfl))
  have hweakV := (Wiener.Evolution.HasDistributionalTimeDerivative.toHasSourceTimeDerivative (h := hV.2.2.2) J (fun _ => rfl))
  have hineq := compact_difference_inequality_of_full_energy_supersolution hab heq
    hU.2.1 hV.2.1 hV.2.2.2 hEu hEv hG hH hVval hSuper
  exact source_path_comparison_of_boundary_order hl hab J U V s r du dv (fun _ => 0)
    hU.1 hV.1 hU.2.1 hV.2.1 (memLp_const _) hU.2.2.1 hV.2.2.1
    hweakU hweakV hineq (Eventually.of_forall fun _ _ _ => by simp) htrace hinit

end Wiener.Evolution

namespace Wiener.Comparison
open Wiener.BoundaryTrace

/-- Actual continuous Sobolev representatives ordered on the lateral boundary
have ordered spatial traces. A full W1p difference is derived from the classes. -/
private theorem spatialTrace_order_of_continuous_values
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (s r : PParabolic.Sobolev p hD) (f g : PParabolic.Space n → ℝ)
    (hs : (s.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] f)
    (hr : (r.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] g)
    (hfc : ContinuousOn f (closure D)) (hgc : ContinuousOn g (closure D))
    (hbd : ∀ x ∈ frontier D, f x ≤ g x) :
    ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl s ξ ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl r ξ := by
  let z := s-r
  have hz : (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => f x-g x) := by
    filter_upwards [Lp.coeFn_sub s.val.fst r.val.fst,hs,hr] with x hsub hsx hrx
    change (s.val.fst-r.val.fst) x = _
    rw [hsub,Pi.sub_apply,hsx,hrx]
  let w : PParabolic.FunctionSpaces.W1pFunction D p.q := {
    toFun := fun x => f x-g x
    grad := fun x i => z.val.snd x i
    memLp := (Lp.memLp z.val.fst).ae_eq hz
    gradMemLp := fun i => (Lp.memLp z.val.snd).eval_piLp i
    hasWeakGradient := (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := z.property) hz (fun _ => EventuallyEq.rfl)) }
  have ht := spatialTrace_nonpos_of_continuous_boundary hn p hD hb hl z w hz
    (hfc.sub hgc) (fun x hx => sub_nonpos.mpr (hbd x hx))
  change ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D, PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl (s-r) ξ ≤ 0 at ht
  rw [map_sub] at ht
  filter_upwards [ht,Lp.coeFn_sub (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl s)
    (PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl r)] with ξ hξ hsub
  rw [hsub,Pi.sub_apply] at hξ
  exact sub_nonpos.mp hξ

/-- The Dirichlet correction contributes zero spatial trace. Thus boundary
order of the actual continuous lifting and barrier supplies the needed order. -/
private theorem spatialTrace_order_of_continuous_lifting_values
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (s l r : PParabolic.Sobolev p hD) (w : PParabolic.FunctionSpaces.DirichletSpace hn p hD hb)
    (hsplit : s = l+PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap w)
    (f g : PParabolic.Space n → ℝ)
    (hlv : (l.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] f)
    (hrv : (r.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] g)
    (hfc : ContinuousOn f (closure D)) (hgc : ContinuousOn g (closure D))
    (hbd : ∀ x ∈ frontier D, f x ≤ g x) :
    ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl s ξ ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl r ξ := by
  have hw0 : PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap w) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace_ker hn p hD hb hl]
    exact w.toClass.property
  rw [hsplit,map_add,hw0,add_zero]
  exact spatialTrace_order_of_continuous_values hn p hD hb hl l r f g hlv hrv hfc hgc hbd

/-- Constant shifts preserve the literal open-cylinder supersolution carrier. -/
theorem _root_.PParabolic.Dirichlet.Comparison.supersolution_add_const_on_cylinder {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (hv : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D a b) v)
    (c : ℝ) :
    PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D a b)
      (fun z => v z+c) := by
  have hs := PParabolic.Supersolutions.Comparison.subsolution_add_const_on_cylinder
    ((PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p (PParabolic.spaceTimeCylinder D a b) v).mp hv) (-c)
  apply (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p (PParabolic.spaceTimeCylinder D a b) (fun z => v z+c)).mpr
  convert hs using 1
  funext z
  ring

end Wiener.Comparison

namespace Wiener.Evolution
open LocalEnergy.Weak Wiener.BoundaryTrace

/-- A continuous energy barrier ordered above the smooth lifting on the entire
parabolic boundary orders the lifted full-energy path. The trace order and the
original joint difference inequality follow from the hypotheses. -/
private theorem smooth_lifted_path_le_continuous_energy_barrier
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D} (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a b : ℝ} (hab : a < b)
    {U V : PParabolic.FunctionSpaces.Evolution.HPath D a b} {s l : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD}
    {w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb}
    {du dv : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb}
    (hU : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hb hp U s du)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hD hb hp (fun _ => 0) s du)
    (hsplit : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, s t = l t+PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t))
    (F : PParabolic.Space n × ℝ → ℝ)
    (hlval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((l t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F (x,t.val)))
    (hFc : ContinuousOn F (closure D ×ˢ Icc a b))
    (hUinit : (U (PParabolic.FunctionSpaces.Evolution.initialTime hab) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F (x,a)))
    {u v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hEu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((s t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (hEv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v H)
    (hVc : ContinuousOn v (closure D ×ˢ Icc a b))
    (hSuper : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) v)
    (hVder : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hb hp V dv)
    (hdv : MemLp dv p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hVrep : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => v (x,t.val)))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), F z ≤ v z) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U t x ≤ V t x := by
  obtain ⟨r,hr,hrep⟩ := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile hD hb hEv
  let R : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD := fun t => r t.val
  have hR : MemLp R p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hr
  have hRrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((R t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => v (x,t.val)) ∧
      ((R t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => H (x,t.val)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hrep
  have hVval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (V.interior t : PParabolic.Space n → ℝ) :=
    Eventually.of_forall fun t => (hVrep (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm
  have hVfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hb hp V R dv := by
    refine ⟨hR,hdv,?_,hVder⟩
    filter_upwards [hRrep] with t ht
    exact ht.1.trans (hVrep (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm
  have htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl (s t) ξ ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p hD hb hl (R t) ξ := by
    filter_upwards [hsplit,hlval,hRrep] with t hst hlt hrt
    apply Comparison.spatialTrace_order_of_continuous_lifting_values hn p hD hb hl
      (s t) (l t) (R t) (w t) hst (fun x => F (x,t.val)) (fun x => v (x,t.val))
      hlt hrt.1
    · exact hFc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨hx,t.property.1.le,t.property.2.le⟩)
    · exact hVc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨hx,t.property.1.le,t.property.2.le⟩)
    · intro x hx
      exact hbd (x,t.val) (Or.inr ⟨hx,t.property.1.le,t.property.2.le⟩)
  have hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, U (PParabolic.FunctionSpaces.Evolution.initialTime hab) x ≤ V (PParabolic.FunctionSpaces.Evolution.initialTime hab) x := by
    filter_upwards [hUinit,hVrep (PParabolic.FunctionSpaces.Evolution.initialTime hab),ae_restrict_mem hD.measurableSet]
      with x hUx hVx hx
    rw [hUx,hVx]
    exact hbd (x,a) (Or.inl ⟨subset_closure hx,rfl⟩)
  exact full_energy_solution_le_energy_supersolution hl hab hU hVfull heq hEu hEv
    hG (hRrep.mono fun _ ht => ht.2.symm) hVval hSuper htrace hinit

end Wiener.Evolution

namespace Wiener.Evolution

/-- The literal physical absolute-time barrier is represented at every closed
time by its continuous H path, with the actual Lp dual derivative. -/
private theorem exists_absolute_time_barrier_path
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {a b : ℝ} (hab : a < b)
    (f : PParabolic.Space n → ℝ) (hf : MemLp f 2 (PParabolic.FunctionSpaces.spatialMeasure D)) (c L t0 : ℝ) :
    ∃ (V : PParabolic.FunctionSpaces.Evolution.HPath D a b) (d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => f x+c+L*|t.val-t0|)) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hb hp V d ∧
      MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let q : PParabolic.FunctionSpaces.ValueLp D := hf.toLp f
  have hone : MemLp (fun _ : PParabolic.Space n => (1 : ℝ)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const _
  let e : PParabolic.FunctionSpaces.ValueLp D := hone.toLp (fun _ => (1 : ℝ))
  obtain ⟨V,d,hV,hder,hd⟩ := exists_absolute_time_offset_path
    (hn := hn) (p := p) (hD := hD) (hb := hb) hp hab q e c L t0
  refine ⟨V,d,?_,hder,hd⟩
  intro t
  rw [hV t]
  filter_upwards [Lp.coeFn_add q ((c+L*|t.val-t0|) • e),
    Lp.coeFn_smul (c+L*|t.val-t0|) e,hf.coeFn_toLp,hone.coeFn_toLp]
    with x hsum hsmul hqx hex
  rw [hsum,Pi.add_apply,hsmul,Pi.smul_apply,smul_eq_mul,hqx,hex]
  ring

/-- The literal physical affine-time barrier has its continuous H path and
canonical constant dual derivative. -/
private theorem exists_affine_time_barrier_path
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {a b : ℝ} (hab : a < b)
    (f : PParabolic.Space n → ℝ) (hf : MemLp f 2 (PParabolic.FunctionSpaces.spatialMeasure D)) (c L : ℝ) :
    ∃ (V : PParabolic.FunctionSpaces.Evolution.HPath D a b) (d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
        (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => f x+c+L*(t.val-a))) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hb hp V d ∧
      MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let q : PParabolic.FunctionSpaces.ValueLp D := hf.toLp f
  have hone : MemLp (fun _ : PParabolic.Space n => (1 : ℝ)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const _
  let e : PParabolic.FunctionSpaces.ValueLp D := hone.toLp (fun _ => (1 : ℝ))
  have hk : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => c+L*(t-a)) := by fun_prop
  have hkd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, HasDerivAt (fun s : ℝ => c+L*(s-a)) L t.val := by
    apply Eventually.of_forall
    intro t
    simpa only [id_eq,mul_one] using
      (((hasDerivAt_id t.val).sub_const a).const_mul L).const_add c
  obtain ⟨V,hV,hder⟩ := exists_scalar_offset_path_with_distributional_derivative
    (hn := hn) (p := p) (hD := hD) (hb := hb) hp hab q e
    (fun t : ℝ => c+L*(t-a)) (fun _ => L) hk.continuous
    (hk.of_le (by norm_num)).contDiffOn.absolutelyContinuousOnInterval hkd
  refine ⟨V,_,?_,hder,memLp_const _⟩
  intro t
  rw [hV t]
  filter_upwards [Lp.coeFn_add q ((c+L*(t.val-a)) • e),
    Lp.coeFn_smul (c+L*(t.val-a)) e,hf.coeFn_toLp,hone.coeFn_toLp]
    with x hsum hsmul hqx hex
  rw [hsum,Pi.add_apply,hsmul,Pi.smul_apply,smul_eq_mul,hqx,hex]
  ring

end Wiener.Evolution

namespace Wiener.LocalEnergy.Weak

/-- Coherent-gradient uniqueness also identifies the full-energy weak equation. -/
private theorem IsWeakSolutionOn.weakIntegral_eq_zero_of_full_energy
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a b)) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by
  obtain ⟨H,hH,heq⟩ := h.2
  obtain ⟨K,_hKm,_hKE,_hKI,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p (hD.prod isOpen_Ioo) u h.1
  have hG := (Wiener.LocalEnergy.Weak.HasEnergyOn.toRawOpen (h := hE)).coherent
  have hKH := ((huniq H hH.1 hH.2).2 φ.val φ.property.1
    φ.property.2.1 φ.property.2.2).2.2
  have hKG := ((huniq G hG.1 hG.2).2 φ.val φ.property.1
    φ.property.2.1 φ.property.2.2).2.2
  have h0 := heq φ
  rw [← hKH,hKG] at h0
  have hm : (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo a b) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rfl
  rw [hm] at h0
  exact h0

/-- Changing the raw value on a cylinder-null set preserves its supersolution
sign and its actual full energy gradient. -/
theorem _root_.PParabolic.IsWeakSupersolution.congr_ae_of_full_energy
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} {u v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) u) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    (huv : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] v) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v G ∧ PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) v := by
  have hEv := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE) huv EventuallyEq.rfl)
  refine ⟨hEv,(Wiener.LocalEnergy.Weak.HasEnergyOn.toRawOpen (h := hEv)).localBochnerSobolev,G,(Wiener.LocalEnergy.Weak.HasEnergyOn.toRawOpen (h := hEv)).coherent,?_⟩
  intro φ hφ
  have hs := (Wiener.LocalEnergy.Weak.IsWeakSupersolutionOn.weakIntegral_nonneg_of_full_energy (h := h) hD hE φ hφ)
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val :=
    huv.mono fun z hz => by simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hz]
  rw [integral_congr_ae heq] at hs
  have hm : (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo a b) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rfl
  rw [hm]
  exact hs

/-- The actual weak solution and full energy carrier survive the representative
change used when adjoining continuous boundary values. -/
theorem _root_.PParabolic.IsWeakSolution.congr_ae_of_full_energy
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    {a b : ℝ} {u v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    (huv : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] v) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v G ∧ PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) v := by
  have hEv := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE) huv EventuallyEq.rfl)
  refine ⟨hEv,?_⟩
  apply (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.weakSolution_iff_exists_raw_equation p (D ×ˢ Ioo a b) v).2
  refine ⟨G,(Wiener.LocalEnergy.Weak.HasEnergyOn.toRawOpen (h := hEv)),?_⟩
  intro φ
  have h0 := (Wiener.LocalEnergy.Weak.IsWeakSolutionOn.weakIntegral_eq_zero_of_full_energy (h := h) hD hE φ)
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val :=
    huv.mono fun z hz => by simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hz]
  rw [integral_congr_ae heq] at h0
  have hm : (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo a b) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rfl
  rw [hm]
  exact h0

end Wiener.LocalEnergy.Weak

namespace Wiener.Comparison
open Wiener.Evolution LocalEnergy.Weak

/-- The actual Poisson lateral barrier supplies every energy and path carrier
needed by source comparison, with its chosen continuous spatial representative. -/
private theorem exists_lateral_barrier_energy_path
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hb hl b)
    (v : PParabolic.Space n → ℝ) (hv : v =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] b.toFun)
    (a d : ℝ) (had : a < d) (c ε A L t0 : ℝ)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hAL : L ≤ A^(p.val-1)) :
    ∃ (V : PParabolic.FunctionSpaces.Evolution.HPath D a d) (dv : PParabolic.FunctionSpaces.Evolution.Time a d → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb)
      (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d (PParabolic.Equation.Internal.Comparison.lateralTimeBarrier v c ε A L t0) H ∧
      PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) (PParabolic.Equation.Internal.Comparison.lateralTimeBarrier v c ε A L t0) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a d, (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Equation.Internal.Comparison.lateralTimeBarrier v c ε A L t0 (x,t.val))) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hb hp V dv ∧
      MemLp dv p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a d) := by
  obtain ⟨hE,_hEN,hSuper,_hSub⟩ := PParabolic.Elliptic.Internal.Comparison.poisson_absolute_time_kink_weak_signs p D hD hb hl b heq
    a d c ε A L t0 had hA hL hAL
  have hAE : PParabolic.Equation.Internal.Comparison.lateralTimeBarrier b.toFun c ε A L t0 =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a d]
      PParabolic.Equation.Internal.Comparison.lateralTimeBarrier v c ε A L t0 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := PParabolic.FunctionSpaces.spatialMeasure D) (ν := volume.restrict (Ioo a d))).ae hv] with z hz
    simp only [PParabolic.Equation.Internal.Comparison.lateralTimeBarrier,hz]
  obtain ⟨hEv,hSv⟩ := hSuper.congr_ae_of_full_energy hD hE hAE
  obtain ⟨_m,_M,_R,_hR,_hball,_hgb,_hbounded,hb2⟩ :=
    PParabolic.Elliptic.Internal.Comparison.poisson_bounded_from_original_data hn p D hD hb hl g hg b htrace heq
  have hv2 : MemLp v 2 (PParabolic.FunctionSpaces.spatialMeasure D) := hb2.ae_eq hv.symm
  obtain ⟨V,dv,hV,hder,hdv⟩ := exists_absolute_time_barrier_path
    (hn := hn) (p := p) (hD := hD) (hb := hb) hp had (fun x => A*v x)
    (hv2.const_mul A) (c+ε) L t0
  refine ⟨V,dv,_,hEv,hSv,?_,hder,hdv⟩
  intro t
  filter_upwards [hV t] with x hx
  rw [hx]
  dsimp only [PParabolic.Equation.Internal.Comparison.lateralTimeBarrier]
  ring

end Wiener.Comparison

namespace Wiener.Comparison
open Wiener.Evolution LocalEnergy.Weak

/-- The actual future bottom barrier, including any constant shift, supplies
the full energy and H-path carriers required by source comparison. -/
private theorem exists_bottom_barrier_energy_path
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (x0 : PParabolic.Space n) (a d : ℝ) (had : a < d) (c K L : ℝ)
    (hSuper : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L)) :
    ∃ (V : PParabolic.FunctionSpaces.Evolution.HPath D a d) (dv : PParabolic.FunctionSpaces.Evolution.Time a d → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb)
      (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d (fun z => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L z+c) H ∧
      PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) (fun z => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L z+c) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a d, (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L (x,t.val)+c)) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hb hp V dv ∧
      MemLp dv p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a d) := by
  have hc : IsCompact (closure (PParabolic.spaceTimeCylinder D a d)) := by
    rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo had.ne]
    exact hb.isCompact_closure.prod isCompact_Icc
  have hC1 : ContDiff ℝ 1 (fun z => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L z+c) :=
    (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a K L).add contDiff_const
  have hE := PParabolic.Equation.Internal.Comparison.contDiff_hasEnergyOn p hC1 D a d hc
  have hS := PParabolic.Dirichlet.Comparison.supersolution_add_const_on_cylinder hSuper c
  let f : PParabolic.Space n → ℝ := fun x => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L (x,a)
  have hfc : Continuous f :=
    (PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x0 a K L).continuous.comp
      (continuous_id.prodMk continuous_const)
  let two : PParabolic.Exponent := ⟨2,by norm_num⟩
  have hf : MemLp f 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    simpa only [two,PParabolic.Exponent.q,ENNReal.ofReal_ofNat] using
      PParabolic.Elliptic.Internal.Comparison.continuous_memLp_bounded_domain two hD hb f hfc
  obtain ⟨V,dv,hV,hder,hdv⟩ := exists_affine_time_barrier_path
    (hn := hn) (p := p) (hD := hD) (hb := hb) hp had f hf c L
  refine ⟨V,dv,_,hE,hS,?_,hder,hdv⟩
  intro t
  filter_upwards [hV t] with x hx
  rw [hx]
  dsimp only [f,PParabolic.Equation.Internal.Comparison.bottomPowerBarrier]
  ring

end Wiener.Comparison

namespace Wiener.Evolution
open LocalEnergy.Weak

private theorem exists_time_in_open_of_ae {S : Set ℝ}
    (hS : IsOpen S) (hne : S.Nonempty) (P : ℝ → Prop)
    (hP : ∀ᵐ t ∂volume.restrict S, P t) : ∃ t, t ∈ S ∧ P t := by
  have hvol : volume S ≠ 0 := hS.measure_ne_zero volume hne
  have hnull : volume.restrict S {t | ¬ P t} = 0 := ae_iff.mp hP
  by_contra hnone
  have hsub : S ⊆ {t | ¬ P t} := by
    intro t ht hPt
    exact hnone ⟨t,ht,hPt⟩
  have hz : volume S = 0 := by
    apply le_antisymm
    · calc
        volume S = volume.restrict S S := by simp [Measure.restrict_apply,hS.measurableSet]
        _ ≤ volume.restrict S {t | ¬ P t} := measure_mono hsub
        _ = 0 := hnull
    · positivity
  exact hvol hz

/-- Any continuous space-time representative of a continuous H path agrees
with that path at every interior time. No PDE or exponent restriction is needed. -/
private theorem continuous_representative_eq_HPath_every_interior_slice
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b) (v : PParabolic.Space n × ℝ → ℝ)
    (hvc : ContinuousOn v (D ×ˢ Ioo a b))
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ) := by
  have hreal : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ ht : t ∈ Ioo a b,
      (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior ⟨t,ht⟩ : PParabolic.Space n → ℝ) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (P := fun t => ∀ ht : t ∈ Ioo a b,
      (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior ⟨t,ht⟩ : PParabolic.Space n → ℝ))).mp
    filter_upwards [hrep] with t ht hmem
    exact ht
  intro t0
  let ρ : ℝ := min ((t0.val-a)/2) ((b-t0.val)/2)
  have hρ : 0 < ρ := lt_min (by linarith [t0.property.1])
    (by linarith [t0.property.2])
  let R : ℕ → ℝ := fun j => min ((1/2 : ℝ)^j) ρ
  let S : ℕ → Set ℝ := fun j => Ioo a b ∩ Metric.ball t0.val (R j)
  have hSopen (j : ℕ) : IsOpen (S j) := isOpen_Ioo.inter Metric.isOpen_ball
  have hSne (j : ℕ) : (S j).Nonempty := by
    refine ⟨t0.val,t0.property,Metric.mem_ball_self ?_⟩
    exact lt_min (pow_pos (by norm_num : (0 : ℝ)<1/2) _) hρ
  have hgood (j : ℕ) : ∃ t, t ∈ S j ∧ ∀ ht : t ∈ Ioo a b,
      (fun x => v (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior ⟨t,ht⟩ : PParabolic.Space n → ℝ) := by
    apply exists_time_in_open_of_ae (hSopen j) (hSne j)
    exact ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hreal
  choose q hq hqgood using hgood
  let τ : ℕ → PParabolic.FunctionSpaces.Evolution.Time a b := fun j => ⟨q j,(hq j).1⟩
  have hτgood (j : ℕ) : (fun x => v (x,(τ j).val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (U.interior (τ j) : PParabolic.Space n → ℝ) := hqgood j (τ j).property
  have hτdist (j : ℕ) : dist (τ j).val t0.val < (1/2 : ℝ)^j :=
    (Metric.mem_ball.mp (hq j).2).trans_le (min_le_left _ _)
  have hpow : Tendsto (fun j : ℕ => (1/2 : ℝ)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hτ : Tendsto τ atTop (𝓝 t0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hpow.eventually (Iio_mem_nhds hε)] with j hj
    exact (hτdist j).trans hj
  have hUτ : Tendsto (fun j => U.interior (τ j)) atTop (𝓝 (U.interior t0)) :=
    U.continuous_interior.continuousAt.tendsto.comp hτ
  obtain ⟨ns,hns,hpoint⟩ :=
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hUτ).exists_seq_tendsto_ae
  have hpointAll : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ∀ j : ℕ,
      v (x,(τ (ns j)).val) = U.interior (τ (ns j)) x := by
    apply ae_all_iff.mpr
    intro j
    exact hτgood (ns j)
  have htime : Tendsto (fun j : ℕ => (τ (ns j)).val) atTop (𝓝 t0.val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hτ.comp hns.tendsto_atTop)
  filter_upwards [hpoint,hpointAll,ae_restrict_mem hD.measurableSet] with x hxp hxe hxD
  have hmap : Tendsto (fun j : ℕ => (x,(τ (ns j)).val)) atTop (𝓝 (x,t0.val)) := by
    simpa only [nhds_prod_eq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).prodMk htime
  have hvAt : ContinuousAt v (x,t0.val) :=
    (hvc (x,t0.val) ⟨hxD,t0.property⟩).continuousAt
      ((hD.prod isOpen_Ioo).mem_nhds ⟨hxD,t0.property⟩)
  have hvlim := (hvAt.tendsto.comp hmap).congr' (Eventually.of_forall fun j => hxe j)
  exact (tendsto_nhds_unique hxp hvlim).symm

/-- An AE order between continuous fields on the physical open cylinder is
pointwise there. -/
private theorem continuous_cylinder_order_of_ae
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (f g : PParabolic.Space n × ℝ → ℝ)
    (hf : ContinuousOn f (D ×ˢ Ioo a b)) (hg : ContinuousOn g (D ×ˢ Ioo a b))
    (hfg : f ≤ᵐ[volume.restrict (D ×ˢ Ioo a b)] g) :
    ∀ z ∈ D ×ˢ Ioo a b, f z ≤ g z := by
  let Ω := D ×ˢ Ioo a b
  have hΩ : IsOpen Ω := hD.prod isOpen_Ioo
  intro z hz
  by_contra hn
  have hpos : {y | 0 < f y-g y} ∈ 𝓝 z :=
    ((hf z hz).continuousAt (hΩ.mem_nhds hz) |>.sub
      ((hg z hz).continuousAt (hΩ.mem_nhds hz))).eventually
      (Ioi_mem_nhds (sub_pos.mpr (lt_of_not_ge hn)))
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (hΩ.mem_nhds hz) hpos)
  have hballΩ : Metric.ball z r ⊆ Ω := fun y hy => (hball hy).1
  have hfalse : ∀ᵐ y ∂volume.restrict (Metric.ball z r), False := by
    filter_upwards [ae_mono (Measure.restrict_mono hballΩ le_rfl) hfg,
      ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hle hy
    exact (not_le_of_gt (sub_pos.mp (hball hy).2)) hle
  have hzvol : volume (Metric.ball z r) = 0 := by
    have hzuniv : (volume.restrict (Metric.ball z r)) univ = 0 := by
      simpa using ae_iff.mp hfalse
    simpa using hzuniv
  exact (Metric.isOpen_ball.measure_pos volume ⟨z,Metric.mem_ball_self hr⟩).ne' hzvol

end Wiener.Evolution

namespace Wiener.Evolution

/-- Negation preserves the literal full energy witness. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness.neg
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a b : ℝ}
    {U : PParabolic.FunctionSpaces.Evolution.HPath D a b} {s : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD}
    {du : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb}
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hb hp U s du) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hb hp (-U) (fun t => -s t) (fun t => -du t) := by
  refine ⟨h.1.neg,h.2.1.neg,?_,h.2.2.2.neg hp⟩
  filter_upwards [h.2.2.1] with t ht
  filter_upwards [ht,Lp.coeFn_neg (s t).val.fst,Lp.coeFn_neg (U.interior t)] with x hx hs hu
  change (-(s t).val.fst) x = (-U.interior t) x
  rw [hs,hu,Pi.neg_apply,Pi.neg_apply,hx]

end Wiener.Evolution

namespace Wiener.Replacement
open Evolution

/-- Oddness of the literal p-flux preserves the zero-forcing full equation. -/
theorem _root_.PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation.neg_zero
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a b : ℝ}
    {s : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD}
    {du : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb}
    (h : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hD hb hp (fun _ => 0) s du) :
    PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hD hb hp (fun _ => 0) (fun t => -s t) (fun t => -du t) := by
  filter_upwards [h] with t ht
  intro z
  have hf : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((-s t).val.snd x)) (z.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      -(∫ x, inner ℝ (PParabolic.Equation.pFlux p ((s t).val.snd x)) (z.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_neg (s t).val.snd] with x hx
    change inner ℝ (PParabolic.Equation.pFlux p ((-(s t).val.snd) x)) (z.gradientLp x) = _
    rw [hx,Pi.neg_apply,PParabolic.Equation.Internal.Evolution.pFlux_neg,inner_neg_left]
  have hz := ht z
  simp only [zero_mul,integral_zero] at hz ⊢
  change -(du t z)+_ = 0
  rw [hf]
  linarith only [hz]

end Wiener.Replacement

namespace Wiener.Comparison
open Wiener.Evolution LocalEnergy.Weak

/-- A future barrier can be chosen to satisfy a prescribed neighborhood
condition and a cap on the complementary parabolic boundary. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_bottom_barrier_neighborhood_cap
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (a d : ℝ) (had : a < d) (x0 : PParabolic.Space n) (hx0 : x0 ∈ closure D)
    (N : Set (PParabolic.Space n × ℝ)) (hN : N ∈ 𝓝 (x0,a)) (M : ℝ) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧
      (n:ℝ)*(K*(p.val/(p.val-1)))^(p.val-1) ≤ L ∧
      let B := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L
      Continuous B ∧ B (x0,a) = 0 ∧
      PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) B ∧
      PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a d) (fun z => -B z) ∧
      (∀ z, a ≤ z.2 → 0 ≤ B z) ∧
      (∀ z ∈ ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d)) \ N, M ≤ B z) := by
  obtain ⟨ρ,hρ,hρN⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small (x0,a) hN
  let r := ρ/4
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨K,L,hK,hL,hflux,hC,hZ,hS,hSub,hBpos,hcap⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_future_bottom_boundary_barriers hn p D a d had x0 hx0 r r M hr hr
  refine ⟨K,L,hK,hL,hflux,hC,hZ,hS,hSub,hBpos,?_⟩
  intro z hz
  apply hcap z hz.1
  by_contra hsep
  push Not at hsep
  have hza : a ≤ z.2 := by
    rcases hz.1 with hbot | hlat
    · exact (Set.mem_singleton_iff.mp hbot.2).symm ▸ le_rfl
    · exact hlat.2.1
  have hlen : 0 ≤ PParabolic.spatialLength (z.1-x0) := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_nonneg _
  have htime : 0 ≤ z.2-a := sub_nonneg.mpr hza
  have hxsq : PParabolic.spatialLength (z.1-x0)^2 ≤ r^2 := pow_le_pow_left₀ hlen hsep.1.le 2
  have htsq : (z.2-a)^2 ≤ r^2 := pow_le_pow_left₀ htime hsep.2.le 2
  have hzball : z ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x0,a) ρ := by
    change Real.sqrt (PParabolic.spatialLength (z.1-x0)^2+(z.2-a)^2) < ρ
    apply (Real.sqrt_lt' hρ).mpr
    dsimp only [r] at hxsq htsq
    nlinarith only [hxsq,htsq,sq_pos_of_pos hρ]
  exact hz.2 (hρN hzball)

end Wiener.Comparison

namespace Wiener.Comparison
open Wiener.Evolution LocalEnergy.Weak

private theorem exists_boundary_barrier_energy_paths
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (a b d : ℝ) (hab : a < b) (hbd : b < d)
    (z0 : PParabolic.Space n × ℝ)
    (hz0 : z0 ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b))
    (N : Set (PParabolic.Space n × ℝ)) (hN : N ∈ 𝓝 z0) (M : ℝ) :
    ∃ B : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn B (closure D ×ˢ Icc a d) ∧ B z0 = 0 ∧
      (∀ z ∈ closure D ×ˢ Icc a d, 0 ≤ B z) ∧
      (∀ z ∈ ((closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d)) \ N, M ≤ B z) ∧
      ∀ c : ℝ, ∃ (V : PParabolic.FunctionSpaces.Evolution.HPath D a d) (dv : PParabolic.FunctionSpaces.Evolution.Time a d → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d (fun z => B z+c) H ∧
        PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a d) (fun z => B z+c) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a d, (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => B (x,t.val)+c)) ∧
        PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hb he V dv ∧
        MemLp dv p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a d) := by
  have had : a < d := hab.trans hbd
  rcases z0 with ⟨x0,t0⟩
  by_cases ht0 : t0 = a
  · subst t0
    have hx0 : x0 ∈ closure D := by
      rcases hz0 with hbot | hlat
      · exact hbot.1
      · exact frontier_subset_closure hlat.1
    obtain ⟨K,L,_hK,_hL,_hflux,hC,hZ,hS,_hSub,hpos,hcap⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.exists_bottom_barrier_neighborhood_cap hn p D a d had x0 hx0 N hN M
    refine ⟨PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x0 a K L,hC.continuousOn,hZ,
      fun z hz => hpos z hz.2.1,hcap,?_⟩
    intro c
    exact exists_bottom_barrier_energy_path hn p hD hb he x0 a d had c K L hS
  · have hlat : x0 ∈ frontier D ∧ t0 ∈ Icc a b := by
      rcases hz0 with hbot | hlat
      · exact False.elim (ht0 (Set.mem_singleton_iff.mp hbot.2))
      · exact hlat
    have ht : t0 ∈ Ioo a d :=
      ⟨lt_of_le_of_ne hlat.2.1 (Ne.symm ht0),hlat.2.2.trans_lt hbd⟩
    obtain ⟨_r,g,β,v,A,L,_hr,hg,_hg01,_hg0,_hgr,hAffine,hPois,hvAE,
      _hvC,_hvBd,_hvPos,hA,hL,hAL,hBC,hBZ,hBN,_hBS,_hBSub,hcap⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.exists_two_sided_lateral_boundary_barriers hn p hp hp2 D hD hDc hb hl a d t0 had ht x0 hlat.1 N hN M
    let B : PParabolic.Space n × ℝ → ℝ := fun z => A*v z.1+L*|z.2-t0|
    refine ⟨B,hBC,hBZ,hBN,hcap,?_⟩
    intro c
    have hdata := exists_lateral_barrier_energy_path hn p hD hb hl he g hg β hAffine
      hPois v hvAE a d had c 0 A L t0 hA hL hAL
    have hfun : PParabolic.Equation.Internal.Comparison.lateralTimeBarrier v c 0 A L t0 = (fun z => B z+c) := by
      funext z
      dsimp only [PParabolic.Equation.Internal.Comparison.lateralTimeBarrier,B]
      ring
    rw [hfun] at hdata
    exact hdata

end Wiener.Comparison

namespace Wiener.Evolution
open LocalEnergy.Weak

/-- The weak representative of the full equation also retains the actual
source Sobolev gradient on almost every time slice. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness.toWeakSolutionOn_with_profile
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a b : ℝ} (hab : a < b)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D a b} {s : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD}
    {du : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb}
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hb hp U s du)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hD hb hp (fun _ => 0) s du) :
    ∃ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G ∧ PParabolic.IsWeakSolution p (D ×ˢ Ioo a b) u ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((s t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) := by
  obtain ⟨u,G,hE,hWeak,hrepU⟩ := (Wiener.Evolution.IsFullEnergyWitness.toWeakSolutionOn_of_forcedEquation (h := h) hab heq)
  obtain ⟨r,_hr,hrep⟩ := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile hD hb hE
  have hR : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((r t.val).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t.val)) ∧
      ((r t.val).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t.val)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hrep
  refine ⟨u,G,hE,hWeak,hrepU,?_⟩
  filter_upwards [hR,hrepU,h.2.2.1] with t hrt hut hst
  have hrs : r t.val = s t := PParabolic.Sobolev.value_injective p hD
    (Lp.ext (hrt.1.trans (hut.trans hst.symm)))
  rw [hrs] at hrt
  exact hrt.2.symm

/-- Boundary order bounds any continuous interior representative pointwise,
without requiring boundary continuity of that representative. -/
private theorem smooth_lifted_regular_representative_le_barrier
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D} (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a b : ℝ} (hab : a < b)
    {U V : PParabolic.FunctionSpaces.Evolution.HPath D a b} {s l : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD}
    {w : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb}
    {du dv : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb}
    (hU : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hb hp U s du)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hD hb hp (fun _ => 0) s du)
    (hsplit : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, s t = l t+PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t))
    (F : PParabolic.Space n × ℝ → ℝ)
    (hlval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((l t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F (x,t.val)))
    (hFc : ContinuousOn F (closure D ×ˢ Icc a b))
    (hUinit : (U (PParabolic.FunctionSpaces.Evolution.initialTime hab) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F (x,a)))
    {u B v : PParabolic.Space n × ℝ → ℝ} {G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hEu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((s t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (hEB : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b B H)
    (hBc : ContinuousOn B (closure D ×ˢ Icc a b))
    (hSuper : PParabolic.IsWeakSupersolution p (D ×ˢ Ioo a b) B)
    (hVder : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hb hp V dv)
    (hdv : MemLp dv p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hVrep : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b,
      (V t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => B (x,t.val)))
    (hbd : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), F z ≤ B z)
    (hvc : ContinuousOn v (D ×ˢ Ioo a b))
    (hvslice : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ)) :
    ∀ z ∈ D ×ˢ Ioo a b, v z ≤ B z := by
  have hpath := smooth_lifted_path_le_continuous_energy_barrier hl hab hU heq hsplit
    F hlval hFc hUinit hEu hG hEB hBc hSuper hVder hdv hVrep hbd
  intro z hz
  let t : PParabolic.FunctionSpaces.Evolution.Time a b := ⟨z.2,hz.2⟩
  have hvC : ContinuousOn (fun x => v (x,t.val)) D :=
    hvc.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx,t.property⟩)
  have hBC : ContinuousOn (fun x => B (x,t.val)) D :=
    hBc.comp (continuousOn_id.prodMk continuousOn_const)
      (fun x hx => ⟨subset_closure hx,t.property.1.le,t.property.2.le⟩)
  have hle : (fun x => v (x,t.val)) ≤ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => B (x,t.val)) := by
    filter_upwards [hvslice t,hpath (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),hVrep (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hv hle hB
    exact hv.trans_le (hle.trans_eq hB)
  exact PParabolic.Equation.Internal.LocalEnergy.Singular.continuous_ae_slice_order_pointwise D hD _ _ hvC hBC hle z.1 hz.1

end Wiener.Evolution

namespace Wiener.Comparison
open Wiener.Evolution LocalEnergy.Weak

private theorem exists_smooth_lifted_boundary_squeeze
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (a b d : ℝ) (hab : a < b) (hbd : b < d) (F : PParabolic.Existence.Replacement.SmoothLifting D a d)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D a d} {s l : PParabolic.FunctionSpaces.Evolution.Time a d → PParabolic.Sobolev p hD}
    {w : PParabolic.FunctionSpaces.Evolution.Time a d → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb}
    {du : PParabolic.FunctionSpaces.Evolution.Time a d → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb}
    (hU : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hD hb he U s du)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hD hb he (fun _ => 0) s du)
    (hsplit : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a d, s t = l t+PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t))
    (hlval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a d,
      ((l t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F.toFun (x,t.val)))
    (hUinit : (U (PParabolic.FunctionSpaces.Evolution.initialTime (hab.trans hbd)) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => F.toFun (x,a)))
    {u v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hEu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a d u G)
    (hG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a d,
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((s t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (hvc : ContinuousOn v (D ×ˢ Ioo a d))
    (hvslice : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a d,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ)) :
    ∀ z0 ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), ∀ ε : ℝ, 0 < ε →
      ∃ (N : Set (PParabolic.Space n × ℝ)) (B : PParabolic.Space n × ℝ → ℝ),
        N ∈ 𝓝 z0 ∧ (∀ z ∈ N, |F.toFun z-F.toFun z0| < ε) ∧
        ContinuousOn B (closure D ×ˢ Icc a d) ∧ B z0 = 0 ∧
        ∀ z ∈ D ×ˢ Ioo a d, |v z-F.toFun z0| ≤ ε+B z := by
  have had : a < d := hab.trans hbd
  have hFc : ContinuousOn F.toFun (closure D ×ˢ Icc a d) :=
    F.smooth.continuousOn.mono F.contains
  have hPK : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d),
      z ∈ closure D ×ˢ Icc a d := by
    intro z hz
    rcases hz with hbot | hlat
    · have ht : z.2 = a := hbot.2
      exact ⟨hbot.1,ht.symm.le,ht.le.trans had.le⟩
    · exact ⟨frontier_subset_closure hlat.1,hlat.2⟩
  obtain ⟨C,hC⟩ := (hb.isCompact_closure.prod (isCompact_Icc (a := a) (b := d))).exists_bound_of_continuousOn hFc
  let M := max C 0
  have hFbound : ∀ z ∈ closure D ×ˢ Icc a d, |F.toFun z| ≤ M := by
    intro z hz
    have hzC : |F.toFun z| ≤ C := by simpa only [Real.norm_eq_abs] using hC z hz
    exact hzC.trans (le_max_left C 0)
  have hnSplit : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a d,
      -s t = -l t+PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (-w t) := by
    filter_upwards [hsplit] with t ht
    simpa only [neg_add,map_neg] using congrArg Neg.neg ht
  have hnLval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a d,
      ((-l t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => -F.toFun (x,t.val)) := by
    filter_upwards [hlval] with t ht
    filter_upwards [ht,Lp.coeFn_neg (l t).val.fst] with x hx hn
    change (-(l t).val.fst) x = _
    rw [hn,Pi.neg_apply,hx]
  have hnInit : ((-U) (PParabolic.FunctionSpaces.Evolution.initialTime had) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => -F.toFun (x,a)) := by
    filter_upwards [hUinit,Lp.coeFn_neg (U (PParabolic.FunctionSpaces.Evolution.initialTime had))] with x hx hn
    change (-(U (PParabolic.FunctionSpaces.Evolution.initialTime had))) x = _
    rw [hn,Pi.neg_apply,hx]
  have hnG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a d,
      (fun x => -G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((-s t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hG] with t ht
    filter_upwards [ht,Lp.coeFn_neg (s t).val.snd] with x hx hn
    change -G (x,t.val) = (-(s t).val.snd) x
    rw [hn,Pi.neg_apply,hx]
  have hnSlice : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a d,
      (fun x => -v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((-U).interior t : PParabolic.Space n → ℝ) := by
    intro t
    filter_upwards [hvslice t,Lp.coeFn_neg (U.interior t)] with x hx hn
    change -v (x,t.val) = (-U.interior t) x
    rw [hn,Pi.neg_apply,hx]
  intro z0 hz0 ε hε
  have hz0P : z0 ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d) := by
    rcases hz0 with hbot | hlat
    · exact Or.inl hbot
    · exact Or.inr ⟨hlat.1,hlat.2.1,hlat.2.2.trans hbd.le⟩
  have hz0K := hPK z0 hz0P
  let c := F.toFun z0
  let N : Set (PParabolic.Space n × ℝ) := {z | |F.toFun z-c| < ε}
  have hFAt : ContinuousAt F.toFun z0 :=
    (F.smooth.continuousOn z0 (F.contains hz0K)).continuousAt
      (F.isOpen.mem_nhds (F.contains hz0K))
  have hN : N ∈ 𝓝 z0 := by
    have hε' : |F.toFun z0-c| < ε := by simpa only [c,sub_self,abs_zero] using hε
    exact (hFAt.sub_const c).abs.eventually (Iio_mem_nhds hε')
  obtain ⟨B,hBC,hBZ,hBN,hcap,hpaths⟩ := exists_boundary_barrier_energy_paths hn p hp hp2
    D hD hDc hb hl he a b d hab hbd z0 hz0 N hN (M+|c|)
  have hbdU : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d),
      F.toFun z ≤ B z+(c+ε) := by
    intro z hz
    have hpos := hBN z (hPK z hz)
    by_cases hzN : z ∈ N
    · have hnear := (abs_lt.mp (show |F.toFun z-c| < ε from hzN)).2
      linarith only [hnear,hpos]
    · have hc := hcap z ⟨hz,hzN⟩
      have hFz := (abs_le.mp (hFbound z (hPK z hz))).2
      linarith [neg_abs_le c]
  have hbdL : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a d),
      -F.toFun z ≤ B z+(-c+ε) := by
    intro z hz
    have hpos := hBN z (hPK z hz)
    by_cases hzN : z ∈ N
    · have hnear := (abs_lt.mp (show |F.toFun z-c| < ε from hzN)).1
      linarith only [hnear,hpos]
    · have hc := hcap z ⟨hz,hzN⟩
      have hFz := (abs_le.mp (hFbound z (hPK z hz))).1
      linarith [le_abs_self c]
  obtain ⟨VU,dU,HU,hEU,hSU,hVU,hDU,hdU⟩ := hpaths (c+ε)
  have hUpper := smooth_lifted_regular_representative_le_barrier hl had hU heq hsplit
    F.toFun hlval hFc hUinit hEu hG hEU (hBC.add continuousOn_const) hSU hDU hdU hVU hbdU hvc hvslice
  obtain ⟨VL,dL,HL,hEL,hSL,hVL,hDL,hdL⟩ := hpaths (-c+ε)
  have hLower := smooth_lifted_regular_representative_le_barrier hl had hU.neg heq.neg_zero hnSplit
    (fun z => -F.toFun z) hnLval hFc.neg hnInit (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hEu)) hnG hEL
    (hBC.add continuousOn_const) hSL hDL hdL hVL hbdL hvc.neg hnSlice
  refine ⟨N,B,hN,fun z hz => hz,hBC,hBZ,?_⟩
  intro z hz
  change |v z-c| ≤ ε+B z
  apply abs_le.mpr
  have hupper := hUpper z hz
  have hlower := hLower z hz
  simp only [Pi.neg_apply] at hlower
  constructor <;> linarith only [hupper,hlower]

end Wiener.Comparison

namespace Wiener.Comparison

private theorem continuousOn_closed_cylinder_of_boundary_squeeze
    {n : ℕ} {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b d : ℝ} (hbd : b < d)
    (F v ubar : PParabolic.Space n × ℝ → ℝ)
    (hvc : ContinuousOn v (D ×ˢ Ioo a d))
    (huInterior : ∀ z ∈ D ×ˢ Ioo a d, ubar z = v z)
    (huBoundary : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), ubar z = F z)
    (hSqueeze : ∀ z0 ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b),
      ∀ ε : ℝ, 0 < ε → ∃ (N : Set (PParabolic.Space n × ℝ)) (B : PParabolic.Space n × ℝ → ℝ),
        N ∈ 𝓝 z0 ∧ (∀ z ∈ N, |F z-F z0| < ε) ∧
        ContinuousOn B (closure D ×ˢ Icc a d) ∧ B z0 = 0 ∧
        ∀ z ∈ D ×ˢ Ioo a d, |v z-F z0| ≤ ε+B z) :
    ContinuousOn ubar (closure D ×ˢ Icc a b) := by
  let K := closure D ×ˢ Icc a b
  let Ω := D ×ˢ Ioo a d
  let P := (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b)
  have hcases : ∀ z ∈ K, z ∈ Ω ∨ z ∈ P := by
    intro z hz
    by_cases ht : z.2 = a
    · exact Or.inr (Or.inl ⟨hz.1,ht⟩)
    · by_cases hx : z.1 ∈ D
      · exact Or.inl ⟨hx,lt_of_le_of_ne hz.2.1 (Ne.symm ht),hz.2.2.trans_lt hbd⟩
      · exact Or.inr (Or.inr ⟨by rw [hD.frontier_eq]; exact ⟨hz.1,hx⟩,hz.2⟩)
  intro z0 hz0
  rcases hcases z0 hz0 with hΩ | hP
  · have hvAt : ContinuousAt v z0 :=
      (hvc z0 hΩ).continuousAt ((hD.prod isOpen_Ioo).mem_nhds hΩ)
    have heq : ubar =ᶠ[𝓝 z0] v := by
      filter_upwards [show ∀ᶠ z in 𝓝 z0, z ∈ Ω from (hD.prod isOpen_Ioo).mem_nhds hΩ] with z hz
      exact huInterior z hz
    exact (hvAt.congr_of_eventuallyEq heq).continuousWithinAt
  · change Tendsto ubar (𝓝[K] z0) (𝓝 (ubar z0))
    rw [huBoundary z0 hP]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,B,hN,hFN,hBC,hBZ,hbound⟩ := hSqueeze z0 hP (ε/2) (half_pos hε)
    have hBCold : ContinuousOn B K := hBC.mono
      (fun z hz => ⟨hz.1,hz.2.1,hz.2.2.trans hbd.le⟩)
    have hBsmall : ∀ᶠ z in 𝓝[K] z0, B z < ε/2 :=
      (hBCold z0 hz0).eventually (Iio_mem_nhds (by rw [hBZ]; exact half_pos hε))
    have hNwithin : ∀ᶠ z in 𝓝[K] z0, z ∈ N :=
      (show ∀ᶠ z in 𝓝 z0, z ∈ N from hN).filter_mono nhdsWithin_le_nhds
    filter_upwards [hNwithin,hBsmall,self_mem_nhdsWithin]
      with z hzN hzB hzK
    rw [Real.dist_eq]
    rcases hcases z hzK with hzΩ | hzP
    · rw [huInterior z hzΩ]
      exact (hbound z hzΩ).trans_lt (by linarith only [hzB])
    · rw [huBoundary z hzP]
      exact (hFN z hzN).trans (by linarith only [hε])

end Wiener.Comparison

namespace Wiener.Comparison
open Wiener.Replacement Wiener.Evolution LocalEnergy.Weak

theorem _root_.PParabolic.Dirichlet.Internal.Comparison.exists_closed_cylinder_smooth_lifted_representative {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val ≠ 2)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsConnected D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (a b δ : ℝ) (hab : a < b) (hδ : 0 < δ)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a (b+δ)) :
    ∃ (hext : a < b+δ) (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
      (W : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ)) (u : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Existence.Internal.Replacement.IsSmoothLiftedSolution hn p hD hDb he hext F 0 W ∧
      ContinuousOn u (closure D ×ˢ Icc a b) ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a (b+δ)) u ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ),
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => W t x+F.toFun (x,t.val))) ∧
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), u z = F.toFun z) := by
  classical
  have ho : IsOpen D := hD
  have hb : Bornology.IsBounded D := hDb
  have hl : PParabolic.Analysis.HasLipschitzBoundary D := hDl
  have hn0 : 0 < (n:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
  have hfrac : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have he : 2*(n:ℝ)/((n:ℝ)+2) < p.val := lt_trans hfrac hp
  have hpRange :
      (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := by
    rcases lt_or_gt_of_ne hp2 with hpSmall | hpLarge
    · exact Or.inl ⟨hp,hpSmall⟩
    · exact Or.inr hpLarge
  have hext : a < b+δ := by linarith
  obtain ⟨W,hW,_huniq,hdata⟩ := PParabolic.Existence.Internal.Replacement.exists_unique_smooth_lifted_solution n hn p
    hpRange D ho hb hl he a (b+δ) hext F 0
  rcases hdata with ⟨L,U,l,s,w,d, hL, hUL, hUinit, _hlMem, hsMem,
    hwMem, hdMem, hrep, hder, hflux⟩
  have hUinitL : U (PParabolic.FunctionSpaces.Evolution.initialTime hext) = L (PParabolic.FunctionSpaces.Evolution.initialTime hext) := by
    simpa using hUinit
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb he U s d := by
    refine ⟨hsMem,hdMem,?_,?_⟩
    · exact hrep.mono (fun _ ht => ht.2.2.2.2)
    · exact hder
  have hforce : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb he (fun _ => 0) s d := by
    filter_upwards [hflux] with t ht
    intro v
    simpa using (ht v).2
  obtain ⟨u,G,hEnergy,hWeak,hrepU,hrepG⟩ :=
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness.toWeakSolutionOn_with_profile hext hfull hforce
  obtain ⟨M,hM,htrace⟩ := Wiener.Replacement.smoothLifting_traceNorm_bound hn p ho hb hl hext F
    U L hUinitL hL l s hsMem w
    (hrep.mono (fun _ ht => ht.2.1))
    (hrep.mono (fun _ ht => ht.2.2.2.1))
  have hzero := Wiener.Replacement.zero_full_energy_witness (hn := hn) (p := p) (D := D)
    (ho := ho) (hb := hb) (hp := he) (a := a) (T := b+δ)
  have hzeroForce : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb he (b := a) (T := b+δ)
      (fun _ => 0) (fun _ => (0 : PParabolic.Sobolev p ho)) (fun _ => 0) := by
    filter_upwards [ae_of_all (PParabolic.FunctionSpaces.Evolution.timeMeasure a (b+δ)) (fun _ => True.intro)] with t _
    intro v
    change (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) v +
      ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D =
      ∫ x, (0 : ℝ) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v) x ∂PParabolic.FunctionSpaces.spatialMeasure D
    have hz : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = 0 :=
      Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)
    have hflux0 : (fun x => inner ℝ
        (PParabolic.Equation.pFlux p ((0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x))
        (v.gradientLp x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => 0) := by
      filter_upwards [hz] with x hx
      rw [hx]
      simp
    rw [integral_congr_ae hflux0]
    simp
  have hcontract := PParabolic.Equation.Internal.Replacement.full_energy_boundary_norm_contraction hn p D ho hb hl he
    a (b+δ) hext U 0 s (fun _ => (0 : PParabolic.Sobolev p ho)) d (fun _ => 0)
    hfull hzero hforce hzeroForce
  have hboundU : ∀ t : PParabolic.FunctionSpaces.Evolution.Time a (b+δ),
      eLpNorm (fun x => U.interior t x) ⊤ (PParabolic.FunctionSpaces.spatialMeasure D) ≤ ENNReal.ofReal M := by
    intro t
    have hc0 := hcontract.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    have hz : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ((0 : PParabolic.FunctionSpaces.ValueLp D) x) = 0 :=
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
    have heq : (fun x => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x -
        ((0 : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ)) (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) : PParabolic.FunctionSpaces.ValueLp D) x) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) := by
      filter_upwards [hz] with x hx
      change U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x - (0 : PParabolic.FunctionSpaces.ValueLp D) x = U (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x
      rw [hx]
      simp
    rw [eLpNorm_congr_ae heq] at hc0
    have hc := hc0.trans htrace
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hc
  have hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (b+δ),
      eLpNorm (fun x => u (x,t.val)) ⊤ (PParabolic.FunctionSpaces.spatialMeasure D) ≤ ENNReal.ofReal M := by
    filter_upwards [hrepU] with t ht
    rw [eLpNorm_congr_ae ht]
    exact hboundU t
  have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (b+δ), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      |u (x,t.val)| ≤ M := by
    filter_upwards [hbound] with t ht
    have htmeas := aestronglyMeasurable_of_eLpNorm_lt_top (ht.trans_lt ENNReal.ofReal_lt_top)
    rw [eLpNorm_exponent_top htmeas] at ht
    filter_upwards [ae_le_eLpNormEssSup (f := fun x => u (x,t.val))
      (μ := PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    have hx' : ENNReal.ofReal |u (x,t.val)| ≤ eLpNormEssSup
        (fun x => u (x,t.val)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
      simpa only [Real.enorm_eq_ofReal_abs] using hx
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp (hx'.trans ht)
  let U1 : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (b+δ) → ℝ := fun y => u (y.1,y.2.val)
  have hU1mem : MemLp U1 p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (b+δ)) := by
    change MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (b+δ) => u (y.1,y.2.val))
      p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (b+δ))
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).2 hEnergy.value_memLp
  have hzeroSlice (t : PParabolic.FunctionSpaces.Evolution.Time a (b+δ)) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (fun _ : PParabolic.Space n => (0:ℝ)) x = (PParabolic.FunctionSpaces.Evolution.HPath.interior (0 : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ)) t) x := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hx.symm
  have hrepJoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (b+δ), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      U1 (x,t) = (U.interior t) x ∧
        (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (b+δ) => (0:ℝ)) (x,t) =
          (PParabolic.FunctionSpaces.Evolution.HPath.interior (0 : PParabolic.FunctionSpaces.Evolution.HPath D a (b+δ)) t) x := by
    filter_upwards [hrepU] with t ht
    filter_upwards [ht,hzeroSlice t] with x hx hz
    exact ⟨hx,hz⟩
  have hnorm0 := hcontract.2 U1 (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a (b+δ) => (0:ℝ))
    hU1mem.aestronglyMeasurable aestronglyMeasurable_const hrepJoint
  have hnorm : eLpNorm U1 ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (b+δ)) ≤ ENNReal.ofReal M := by
    have h := hnorm0.trans htrace
    simpa only [Pi.zero_apply, sub_zero] using h
  have hjoint : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (b+δ), |U1 y| ≤ M := by
    rw [eLpNorm_exponent_top hU1mem.aestronglyMeasurable] at hnorm
    filter_upwards [ae_le_eLpNormEssSup (f := U1)
      (μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (b+δ))] with y hy
    have hy' : ENNReal.ofReal |U1 y| ≤
        eLpNormEssSup U1 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a (b+δ)) := by
      simpa only [Real.enorm_eq_ofReal_abs] using hy
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp (hy'.trans hnorm)
  have hraw : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b+δ), |u z| ≤ M := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (D := D) (b := a) (T := b+δ)
      (P := fun z => |u z| ≤ M)).mp
    simpa only [U1] using hjoint
  have hopen : IsOpen (D ×ˢ Ioo a (b+δ)) := ho.prod isOpen_Ioo
  have hmeasure : (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo a (b+δ)) =
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b+δ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rfl
  have hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a (b+δ)), |u z| ≤ M := by
    rw [hmeasure]
    exact hraw
  obtain ⟨v,hvAE,hvP⟩ := (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_homogeneous_regularity hn p hpRange).1
    (D ×ˢ Ioo a (b+δ)) hopen u hWeak M hM hbound
  have hvAEcyl : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b+δ)] u := by
    rwa [hmeasure] at hvAE
  have hvSliceAE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (b+δ),
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ) := by
    have hVU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (b+δ),
        (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t.val)) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hvAEcyl)
    filter_upwards [hVU,hrepU] with t hvt hut
    exact hvt.trans hut
  have hvSlices := Wiener.Evolution.continuous_representative_eq_HPath_every_interior_slice ho U v hvP.1 hvSliceAE
  have hInit : (U (PParabolic.FunctionSpaces.Evolution.initialTime hext) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => F.toFun (x,a)) := by
    rw [hUinitL]
    exact hL (PParabolic.FunctionSpaces.Evolution.initialTime hext)
  have hsplit : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (b+δ),
      s t = l t+PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) :=
    hrep.mono (fun _ ht => ht.2.2.2.1)
  have hlval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a (b+δ),
      ((l t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => F.toFun (x,t.val)) :=
    hrep.mono (fun _ ht => ht.2.1)
  have hOldTop : b < b+δ := lt_add_of_pos_right b hδ
  have hSqueeze := Wiener.Comparison.exists_smooth_lifted_boundary_squeeze hn p hp hp2 D ho hDc hb hl he
    a b (b+δ) hab hOldTop F hfull hforce hsplit hlval hInit hEnergy hrepG hvP.1 hvSlices
  let ubar : PParabolic.Space n × ℝ → ℝ := fun z =>
    if z ∈ D ×ˢ Ioo a (b+δ) then v z
    else if z.2 = b+δ then W (PParabolic.FunctionSpaces.Evolution.terminalTime hext) z.1+F.toFun z else F.toFun z
  have huInterior : ∀ z ∈ D ×ˢ Ioo a (b+δ), ubar z = v z := by
    intro z hz
    simp only [ubar,if_pos hz]
  have huBoundary : ∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), ubar z = F.toFun z := by
    intro z hz
    have htime : z.2 ≤ b := by
      rcases hz with hbot | hlat
      · have ht : z.2 = a := hbot.2
        exact ht.le.trans hab.le
      · exact hlat.2.2
    have hnot : z ∉ D ×ˢ Ioo a (b+δ) := by
      intro hzU
      rcases hz with hbot | hlat
      · have ht : z.2 = a := hbot.2
        exact (lt_irrefl a) (ht ▸ hzU.2.1)
      · rw [ho.frontier_eq] at hlat
        exact hlat.1.2 hzU.1
    simp only [ubar,if_neg hnot,if_neg (ne_of_lt (htime.trans_lt hOldTop))]
  have huC : ContinuousOn ubar (closure D ×ˢ Icc a b) :=
    Wiener.Comparison.continuousOn_closed_cylinder_of_boundary_squeeze ho hOldTop F.toFun v ubar
      hvP.1 huInterior huBoundary hSqueeze
  have hDomain : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b+δ), z ∈ D ×ˢ Ioo a (b+δ) := by
    rw [← hmeasure]
    exact ae_restrict_mem hopen.measurableSet
  have huAE : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b+δ)] ubar := by
    filter_upwards [hvAEcyl,hDomain] with z hvz hz
    exact hvz.symm.trans (huInterior z hz).symm
  obtain ⟨_huEnergy,huWeak⟩ := hWeak.congr_ae_of_full_energy ho hEnergy huAE
  have hUW : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ), (U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => W t x+F.toFun (x,t.val)) := by
    intro t
    rw [hUL]
    filter_upwards [Lp.coeFn_add (W t) (L t),hL t] with x hsum hLx
    change (W t+L t) x = _
    rw [hsum,Pi.add_apply,hLx]
  have huSlices : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a (b+δ),
      (fun x => ubar (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => W t x+F.toFun (x,t.val)) := by
    intro t
    by_cases hta : t.val = a
    · have ht : t = PParabolic.FunctionSpaces.Evolution.initialTime hext := Subtype.ext hta
      subst t
      filter_upwards [hInit,hUW (PParabolic.FunctionSpaces.Evolution.initialTime hext),ae_restrict_mem ho.measurableSet]
        with x hIx hUWx hxD
      change ubar (x,a) = W (PParabolic.FunctionSpaces.Evolution.initialTime hext) x+F.toFun (x,a)
      rw [huBoundary (x,a) (Or.inl ⟨subset_closure hxD,rfl⟩)]
      exact hIx.symm.trans hUWx
    · by_cases htd : t.val = b+δ
      · have ht : t = PParabolic.FunctionSpaces.Evolution.terminalTime hext := Subtype.ext htd
        subst t
        apply Eventually.of_forall
        intro x
        have hnot : (x,b+δ) ∉ D ×ˢ Ioo a (b+δ) := fun hz => (lt_irrefl (b+δ)) hz.2.2
        simp only [ubar,PParabolic.FunctionSpaces.Internal.Evolution.terminalTime_val,if_neg hnot]
        rfl
      · let τ : PParabolic.FunctionSpaces.Evolution.Time a (b+δ) :=
          ⟨t.val,lt_of_le_of_ne t.property.1 (Ne.symm hta),lt_of_le_of_ne t.property.2 htd⟩
        filter_upwards [hvSlices τ,hUW t,ae_restrict_mem ho.measurableSet] with x hvx hUWx hxD
        rw [huInterior (x,t.val) ⟨hxD,τ.property⟩]
        exact hvx.trans hUWx
  exact ⟨hext,he,W,ubar,hW,huC,huWeak,huSlices,huBoundary⟩

end Wiener.Comparison
