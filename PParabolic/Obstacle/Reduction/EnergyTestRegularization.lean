/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.ObstacleMeasure
public import PParabolic.Obstacle.Reduction.EnergyLocalData
import PParabolic.Equation.Weak.Testing.DiagonalPairing
import PParabolic.Equation.Weak.Testing.TruncationLevelRemoval
import PParabolic.Equation.Weak.Testing.TruncationTerminalWindows
public import PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.TerminalTruncation
import PParabolic.Obstacle.Reduction.BoundaryTruncation
import PParabolic.Obstacle.Reduction.SourceMeasure
import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence
import PParabolic.Equation.Weak.Testing.DoubleSmoothingTests
import PParabolic.Equation.Weak.Testing.FixedLevelLimits
import PParabolic.Equation.Weak.Testing.TruncationGradient

/-! # Obstacle energy test regularization

This module assembles fixed-data and supplied-data regularization for obstacle
energy tests on an arbitrary reference domain.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal Topology

namespace PParabolic.GeneralReference

/-- (manuscript, `subsec:capacity-foundations`; `subsec:penalization`): assemble once the canonical
bounded representative, its actual obstacle Riesz measure, the same coherent gradient, all
positive-truncation zero-trace profiles, and the signed smooth-test identity. The witnesses are
fixed across all truncation levels and finite horizons. -/
theorem obstacle_energy_test_regularization_fixed_data
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) :
    let U : Set (Space n × ℝ) := GeneralReference.continuation D b
    let K : Set (Space n × ℝ) := tsupport ψ.function
    let μ : Measure U := GeneralReference.obstacleMeasure hn p hp D b ψ
    ∃ a : ℝ, 0 ≤ a ∧ (∀ y, ψ.function y ≤ a) ∧
      ∃ u : Space n × ℝ → ℝ, ∃ G : Space n × ℝ → HilbertVec n,
        (∀ z : U, (u z.val : EReal) = GeneralReference.balayage p D b ψ z) ∧
        IsWeakSupersolution p U u ∧
        (∀ z : U, 0 ≤ u z.val ∧ u z.val ≤ a) ∧
        (∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ D.carrier, ∀ t ∈ Ioo b (b + δ), u (x, t) = 0) ∧
        (∀ ε : ℝ, 0 < ε →
          ∃ N : Set (Space n), IsOpen N ∧ frontier D.carrier ⊆ N ∧
            (∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t →
              max (u (x, t) - ε) 0 = 0) ∧
            ∀ T : ℝ, b < T →
              ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
                MemLp w p.q (volume.restrict (Ioo b T)) ∧
                ∀ᵐ t ∂volume.restrict (Ioo b T),
                  ((w t).val.fst : Space n → ℝ) =ᵐ[
                    FunctionSpaces.spatialMeasure D.carrier]
                    fun x => max (u (x, t) - ε) 0) ∧
        Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
        (∀ φ : Analysis.smoothTestSubmodule U,
          Integrable (Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
            (volume.restrict U) ∧
          (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
            ∫ z : U, φ.val z.val ∂μ) ∧
        μ.support ⊆ {z : U | z.val ∈ K} ∧
        μ Set.univ = μ (Subtype.val ⁻¹' K) ∧
        μ (Subtype.val ⁻¹' K) < ⊤ := by
  classical
  dsimp only
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  let K : Set (Space n × ℝ) := tsupport ψ.function
  let μ : Measure U := GeneralReference.obstacleMeasure hn p hp D b ψ
  let a : ℝ := Classical.choose ψ.bounded
  have ha : 0 ≤ a := by
    have hψa (y : Space n × ℝ) : ψ.function y ≤ a :=
      Classical.choose_spec ψ.bounded ⟨y, rfl⟩
    exact (ψ.nonneg (0, 0)).trans (hψa (0, 0))
  have hψa (y : Space n × ℝ) : ψ.function y ≤ a :=
    Classical.choose_spec ψ.bounded ⟨y, rfl⟩
  obtain ⟨u, hucoe, huweak, hunonneg, hubound, hinitial, htrunc⟩ :=
    PParabolic.GeneralReference.obstacle_boundary_truncation hn p hp D b ψ
  have hU : IsOpen U := by
    change IsOpen (D.carrier ×ˢ Ioi b)
    exact D.geometry.1.prod isOpen_Ioi
  have hprovider := GeneralReference.existsUnique_obstacleMeasure hn p hp D b ψ
  have hpotential :
      GeneralReference.IsPotentialRieszMeasure p U
        (GeneralReference.balayage p D b ψ) μ := by
    change GeneralReference.IsPotentialRieszMeasure p U
      (GeneralReference.balayage p D b ψ)
      (Classical.choose hprovider.exists)
    exact Classical.choose_spec hprovider.exists
  obtain ⟨_hopen, v, hv, hRiesz⟩ := hpotential
  have hEq : EqOn v u U := by
    intro z hz
    apply EReal.coe_injective
    calc
      (v z : EReal) = GeneralReference.balayage p D b ψ ⟨z, hz⟩ := hv ⟨z, hz⟩
      _ = (u z : EReal) := (hucoe ⟨z, hz⟩).symm
  have hRieszU :=
    PParabolic.IsRieszMeasure.congr_on p U hU v u hEq μ hRiesz
  rcases hRieszU with ⟨hμlocal, _hμregular, G, hG, hrepresentation⟩
  have hsource := PParabolic.GeneralReference.obstacleMeasure_support_subset_tsupport hn p hp D b ψ
  change (∃ G' : Space n × ℝ → HilbertVec n,
      Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U
        (fun z => if hz : z ∈ U then
          (GeneralReference.balayage p D b ψ ⟨z, hz⟩).toReal else 0) G' ∧
      _) ∧ μ.support ⊆ {z : U | z.val ∈ K} at hsource
  have hmass := PParabolic.GeneralReference.obstacleMeasure_mass_eq_tsupport_mass_and_lt_top hn p hp D b ψ
  change μ Set.univ = μ (Subtype.val ⁻¹' K) ∧
    μ (Subtype.val ⁻¹' K) < ⊤ at hmass
  refine ⟨a, ha, hψa, u, G, hucoe, huweak, ?_, hinitial, htrunc,
    hG, hrepresentation, hsource.2, hmass.1, hmass.2⟩
  intro z
  exact ⟨hunonneg z, hubound a hψa z⟩

/-- (manuscript, `subsec:capacity-foundations`; `subsec:penalization`): every nonnegative smooth
test bounded by the obstacle height has source pairing at most the height times the mass of the
fixed compact obstacle support. This is the measure-side bound needed for the regularized tests. -/
theorem obstacle_energy_test_regularization_capped_source_bound
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) (a : ℝ)
    (φ : Analysis.smoothTestSubmodule (GeneralReference.continuation D b))
    (hφ : ∀ z, 0 ≤ φ.val z ∧ φ.val z ≤ a) :
    let U : Set (Space n × ℝ) := GeneralReference.continuation D b
    let K : Set (Space n × ℝ) := tsupport ψ.function
    let μ : Measure U := GeneralReference.obstacleMeasure hn p hp D b ψ
    Integrable (fun z : U => φ.val z.val) μ ∧
      (∫ z : U, φ.val z.val ∂μ) ≤ a * (μ (Subtype.val ⁻¹' K)).toReal := by
  classical
  dsimp only
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  let K : Set (Space n × ℝ) := tsupport ψ.function
  let μ : Measure U := GeneralReference.obstacleMeasure hn p hp D b ψ
  have hmass := PParabolic.GeneralReference.obstacleMeasure_mass_eq_tsupport_mass_and_lt_top hn p hp D b ψ
  change μ Set.univ = μ (Subtype.val ⁻¹' K) ∧ μ (Subtype.val ⁻¹' K) < ⊤ at hmass
  have hprovider := GeneralReference.existsUnique_obstacleMeasure hn p hp D b ψ
  have hpotential :
      GeneralReference.IsPotentialRieszMeasure p U
        (GeneralReference.balayage p D b ψ) μ := by
    change GeneralReference.IsPotentialRieszMeasure p U
      (GeneralReference.balayage p D b ψ)
      (Classical.choose hprovider.exists)
    exact Classical.choose_spec hprovider.exists
  rcases hpotential with ⟨_hopen, _v, _hv, hRiesz⟩
  rcases hRiesz with ⟨hμlocal, _hμregular, _hrepresentation⟩
  have hφintegrable : Integrable (fun z : U => φ.val z.val) μ :=
    @Analysis.Internal.PotentialTheory.SmoothFunctionalMeasure.integrable_restrictSmoothTest
      n U μ hμlocal φ
  have hμfinite : μ Set.univ < ⊤ := hmass.1 ▸ hmass.2
  let hfiniteInst : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hconstant : Integrable (fun _ : U => a) μ :=
    (integrable_const_iff).2 (Or.inr hfiniteInst)
  have hφle : (fun z : U => φ.val z.val) ≤ᵐ[μ] fun _ => a := by
    filter_upwards with z
    exact (hφ z.val).2
  have hintegral := integral_mono_ae hφintegrable hconstant hφle
  have hconstantIntegral : (∫ z : U, a ∂μ) = a * (μ Set.univ).toReal := by
    simp only [integral_const, Measure.real, smul_eq_mul, mul_comm]
  refine ⟨hφintegrable, ?_⟩
  calc
    (∫ z : U, φ.val z.val ∂μ) ≤ ∫ z : U, a ∂μ := hintegral
    _ = a * (μ Set.univ).toReal := hconstantIntegral
    _ = a * (μ (Subtype.val ⁻¹' K)).toReal := by rw [hmass.1]

end PParabolic.GeneralReference

namespace PParabolic.GeneralReference

private theorem obstacle_energy_test_derivatives_zero {n : ℕ}
    (φ : Space n × ℝ → ℝ) {z : Space n × ℝ}
    (hz : z ∉ tsupport φ) :
    Equation.LocalEnergy.Weak.testTimeDerivative φ z = 0 ∧
      Equation.LocalEnergy.Weak.testSpatialGradient φ z = 0 := by
  have hderiv := fderiv_of_notMem_tsupport ℝ hz
  constructor
  · simp [Equation.LocalEnergy.Weak.testTimeDerivative, hderiv]
  · apply PiLp.ext
    intro i
    simp [Equation.LocalEnergy.Weak.testSpatialGradient, hderiv]

private theorem obstacle_energy_pairing_transfer {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b R a ε : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (c : ObstacleEnergyCore p D b R a ε u G)
    (C : Set (Space n × ℝ))
    (hCU : C ⊆ GeneralReference.continuation D b)
    (hCB : C ⊆ c.B)
    (φ : Analysis.smoothTestSubmodule (GeneralReference.continuation D b))
    (hφ : tsupport φ.val ⊆ C) :
    (∫ z in GeneralReference.continuation D b,
      Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
      PParabolic.Equation.LocalEnergy.Weak.obstacleEnergyPairing c.f c.F φ.val := by
  let g : Space n × ℝ → ℝ := fun z =>
    -c.f z * Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
      inner ℝ (c.F z) (Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
  have hpoint (z : Space n × ℝ) :
      Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z = g z := by
    by_cases hz : z ∈ tsupport φ.val
    · have hzB : z ∈ c.B := hCB (hφ hz)
      simp only [Equation.LocalEnergy.Weak.weakIntegrand, g]
      rw [c.agreement.1 hzB, c.agreement.2.2 hzB]
    · have hzero := obstacle_energy_test_derivatives_zero φ.val hz
      simp [g, Equation.LocalEnergy.Weak.weakIntegrand, hzero.1, hzero.2]
  have hgzero (z : Space n × ℝ)
      (hz : z ∉ GeneralReference.continuation D b) : g z = 0 := by
    have hzφ : z ∉ tsupport φ.val := fun hm =>
      hz (hCU (hφ hm))
    have hzero := obstacle_energy_test_derivatives_zero φ.val hzφ
    simp [g, hzero.1, hzero.2]
  calc
    _ = ∫ z in GeneralReference.continuation D b, g z := by
      apply setIntegral_congr_ae
      · exact (D.geometry.1.prod isOpen_Ioi).measurableSet
      · filter_upwards with z hz
        exact hpoint z
    _ = ∫ z, g z := setIntegral_eq_integral_of_forall_compl_eq_zero hgzero
    _ = PParabolic.Equation.LocalEnergy.Weak.obstacleEnergyPairing c.f c.F φ.val := rfl

private theorem obstacle_energy_weighted_transfer {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n) (b R a ε : ℝ)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (c : ObstacleEnergyCore p D b R a ε u G) (χ : ℝ → ℝ)
    (hχ : PParabolic.Regularity.LocalEnergy.terminalTruncationCutoff b R χ) (hε : 0 < ε) :
    PParabolic.Equation.LocalEnergy.Weak.obstacleEnergyWeighted ε χ c.f c.H c.F =
      PParabolic.Equation.LocalEnergy.Weak.terminalOriginalWeighted p D b R ε χ u G := by
  let q : Set (Space n × ℝ) := D.carrier ×ˢ Ioo b R
  let f : Space n × ℝ → ℝ := fun z =>
    -deriv χ z.2 * PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (c.f z) +
      χ z.2 * (if ε < c.f z then inner ℝ (c.F z) (c.H z) else 0)
  let g : Space n × ℝ → ℝ := fun z =>
    -deriv χ z.2 * PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (u z) +
      χ z.2 * (if ε < u z then ‖G z‖ ^ p.val else 0)
  have hinside (z : Space n × ℝ) (hz : z ∈ q) : f z = g z := by
    have htrunc := c.truncation z hz
    have hlevel : ε < c.f z ↔ ε < u z := by
      constructor
      · intro hf
        by_contra hu
        have hright : max (u z - ε) 0 = 0 :=
          max_eq_right (sub_nonpos.mpr (le_of_not_gt hu))
        have hleft : max (c.f z - ε) 0 = c.f z - ε :=
          max_eq_left (le_of_lt (sub_pos.mpr hf))
        rw [hleft, hright] at htrunc
        linarith [sub_pos.mpr hf]
      · intro hu
        by_contra hf
        have hleft : max (c.f z - ε) 0 = 0 :=
          max_eq_right (sub_nonpos.mpr (le_of_not_gt hf))
        have hright : max (u z - ε) 0 = u z - ε :=
          max_eq_left (le_of_lt (sub_pos.mpr hu))
        rw [hleft, hright] at htrunc
        linarith [sub_pos.mpr hu]
    have hprimitive :
        PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (c.f z) =
          PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive ε (u z) := by
      simp only [PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive]
      rw [htrunc]
    by_cases hf : ε < c.f z
    · have hu : ε < u z := hlevel.mp hf
      obtain ⟨hfu, hHG, hFG⟩ := c.active z hz hu
      simp only [f, g, if_pos hf, if_pos hu]
      rw [hprimitive, hHG, hFG, real_inner_comm,
        Equation.Internal.inner_self_pFlux]
    · have hu : ¬ ε < u z := fun hu => hf (hlevel.mpr hu)
      simp [f, g, hprimitive, hf, hu]
  have houtside (z : Space n × ℝ) (hz : z ∉ q) : f z = 0 := by
    rcases not_and_or.mp hz with hx | ht
    · have hfzero : c.f z = 0 := c.outside z hx
      simp [f, PParabolic.Regularity.LocalEnergy.terminalTruncationSquarePrimitive, hfzero, hε.le]
    · have hχzero : χ z.2 = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hs => ht (hχ.2.2.1 hs))
      have hχ'zero : deriv χ z.2 = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hs =>
          ht (hχ.2.2.1 ((tsupport_deriv_subset (f := χ)) hs)))
      simp [f, hχzero, hχ'zero]
  unfold PParabolic.Equation.LocalEnergy.Weak.obstacleEnergyWeighted PParabolic.Equation.LocalEnergy.Weak.terminalOriginalWeighted
  change (∫ z, f z) = ∫ z in q, g z
  calc
    (∫ z, f z) = ∫ z in q, f z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero houtside).symm
    _ = ∫ z in q, g z := by
      apply setIntegral_congr_ae
      · exact (D.geometry.1.prod isOpen_Ioo).measurableSet
      · filter_upwards with z hz
        exact hinside z hz

private theorem obstacle_energy_goal_of_data {n : ℕ}
    (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    (b a : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hdata : ObstacleEnergyData p D b a u G)
    (μ : Measure (GeneralReference.continuation D b)) (K : Set (Space n × ℝ))
    (hsourceBound : ∀
      (φ : Analysis.smoothTestSubmodule (GeneralReference.continuation D b)),
      (∀ z, 0 ≤ φ.val z ∧ φ.val z ≤ a) →
      0 ≤ ∫ z : GeneralReference.continuation D b, φ.val z.val ∂μ ∧
        (∫ z : GeneralReference.continuation D b, φ.val z.val ∂μ) ≤
          a * (μ (Subtype.val ⁻¹' K)).toReal) :
    ∀ ε : ℝ, 0 < ε → ∀ᵐ T ∂volume.restrict (Ioi b),
      ∃ (C : Set (Space n × ℝ))
        (φ : ℕ → Analysis.smoothTestSubmodule (GeneralReference.continuation D b)),
        IsCompact C ∧ C ⊆ GeneralReference.continuation D b ∧
        (∀ j, tsupport (φ j).val ⊆ C) ∧
        (∀ j z, 0 ≤ (φ j).val z ∧ (φ j).val z ≤ a) ∧
        (∀ j,
          0 ≤ ∫ z : GeneralReference.continuation D b, (φ j).val z.val ∂μ ∧
          (∫ z : GeneralReference.continuation D b, (φ j).val z.val ∂μ) ≤
            a * (μ (Subtype.val ⁻¹' K)).toReal) ∧
        (∀ᵐ t ∂volume.restrict (Ioo b T),
          FunctionSpaces.HasWeakGradientOn D.carrier
            (fun x => max (u (x, t) - ε) 0)
            (fun x i => if ε < u (x, t) then G (x, t) i else 0)) ∧
    Filter.Tendsto (fun j => ∫ z in GeneralReference.continuation D b,
          Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z)
        Filter.atTop (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G)) := by
  intro ε hε
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  have hlocal (R : ℝ) (hbR : b < R) :
      ∀ᵐ T ∂volume.restrict (Ioo b R),
        ∃ (C : Set (Space n × ℝ))
          (φ : ℕ → Analysis.smoothTestSubmodule U),
          IsCompact C ∧ C ⊆ U ∧
          (∀ j, tsupport (φ j).val ⊆ C) ∧
          (∀ j z, 0 ≤ (φ j).val z ∧ (φ j).val z ≤ a) ∧
          (∀ j, 0 ≤ ∫ z : U, (φ j).val z.val ∂μ ∧
            (∫ z : U, (φ j).val z.val ∂μ) ≤
              a * (μ (Subtype.val ⁻¹' K)).toReal) ∧
          (∀ᵐ t ∂volume.restrict (Ioo b T),
            FunctionSpaces.HasWeakGradientOn D.carrier
              (fun x => max (u (x, t) - ε) 0)
              (fun x i => if ε < u (x, t) then G (x, t) i else 0)) ∧
          Filter.Tendsto (fun j => ∫ z in U,
            Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z)
            Filter.atTop (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G)) := by
    have hflux :
        Integrable (fun z => if ε < u z then ‖G z‖ ^ p.val else 0)
          (volume.restrict (D.carrier ×ˢ Ioo b R)) := by
      obtain ⟨c⟩ := PParabolic.GeneralReference.obstacle_energy_local_core p D b a u G hdata R ε hbR hε
      exact c.integrableDissipation
    have hwindows := PParabolic.Equation.LocalEnergy.Weak.obstacle_energy_terminal_windows
      p D b a u G hdata R ε hbR hε hflux
    filter_upwards [hwindows, ae_restrict_mem measurableSet_Ioo] with T hT hTR
    obtain ⟨χ, hχcut, hterminal⟩ := hT
    obtain ⟨c⟩ := PParabolic.GeneralReference.obstacle_energy_local_core p D b a u G hdata R ε hbR hε
    obtain ⟨C, ρ, hC, hCU, hρ, hCB, hdouble⟩ :=
      PParabolic.Equation.LocalEnergy.Weak.obstacle_energy_double_tests p D b R a ε u G hdata.nonneg hε c
    have hsmallEvent : ∀ᶠ l : ℕ in Filter.atTop,
        (Analysis.Internal.SpatialLpMollification.sequenceRadius l).val < ρ := by
      exact Analysis.Internal.SpatialLpMollification.tendsto_sequenceRadius.eventually
        (Iio_mem_nhds hρ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsmallEvent
    have hshift : Filter.Tendsto (fun l : ℕ => l + N) Filter.atTop Filter.atTop := by
      apply Filter.tendsto_atTop.2
      intro m
      filter_upwards [Filter.eventually_atTop.2 ⟨m, fun l hl => hl⟩] with l hl
      omega
    let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    have hδ (k : ℕ) : 0 < δ k := by
      dsimp [δ]
      positivity
    let radius : ℕ → Analysis.Internal.SpatialLpMollification.Radius :=
      fun l => Analysis.Internal.SpatialLpMollification.sequenceRadius (l + N)
    have hradius (l : ℕ) : (radius l).val < ρ := by
      apply hN (l + N)
      omega
    let raw (j k l : ℕ) : Space n × ℝ → ℝ :=
      PParabolic.Equation.LocalEnergy.Weak.obstacleEnergyRawTest ε (δ k) (radius l) (χ j) c.f
    have hraw (j k l : ℕ) :
        ContDiff ℝ (⊤ : ℕ∞) (raw j k l) ∧ tsupport (raw j k l) ⊆ C ∧
          ∀ z, 0 ≤ raw j k l z ∧ raw j k l z ≤ a := by
      dsimp [raw]
      exact hdouble (χ j) (hχcut j) (δ k) (hδ k) (radius l) (hradius l)
    let φ : ℕ → ℕ → ℕ → Analysis.smoothTestSubmodule U := fun j k l =>
      ⟨raw j k l, (hraw j k l).1,
        HasCompactSupport.of_support_subset_isCompact hC (fun z hz =>
          (hraw j k l).2.1 (subset_tsupport (raw j k l) hz)),
        (hraw j k l).2.1.trans hCU⟩
    have hSupport (j k l : ℕ) : tsupport (φ j k l).val ⊆ C :=
      (hraw j k l).2.1
    have hCap (j k l : ℕ) (z : Space n × ℝ) :
        0 ≤ (φ j k l).val z ∧ (φ j k l).val z ≤ a := by
      exact (hraw j k l).2.2 z
    have hRadius (j k : ℕ) :
        Filter.Tendsto (fun l => PParabolic.Equation.LocalEnergy.Weak.obstacleEnergyPairing c.f c.F
          (φ j k l).val) Filter.atTop
          (𝓝 (PParabolic.Equation.LocalEnergy.Weak.obstacleEnergyWeightedSmooth ε (δ k) (χ j) c.f c.H c.F)) := by
      have hfixed := PParabolic.Equation.LocalEnergy.Weak.obstacle_energy_fixed_level_limit p c.f c.H c.F
        c.f2 c.compactf c.Hp c.Fdual c.spatial a hdata.nonneg c.range
        ε (δ k) hε (hδ k) (χ j) (hχcut j).1 (hχcut j).2.1
      have hfixedShift := hfixed.comp hshift
      simpa [Function.comp_def, PParabolic.Equation.LocalEnergy.Weak.obstacleEnergyPairing, φ, raw, radius,
        PParabolic.Equation.LocalEnergy.Weak.obstacleEnergyRawTest, PParabolic.Equation.LocalEnergy.Weak.obstacleEnergyWeightedSmooth,
        PParabolic.Equation.LocalEnergy.Weak.obstacleEnergyPrimitive, FunctionSpaces.Internal.SobolevTruncation.positiveApprox,
        FunctionSpaces.Internal.SobolevTruncation.gStep] using hfixedShift
    let V : ℕ → ℕ → ℝ := fun j k =>
      PParabolic.Equation.LocalEnergy.Weak.obstacleEnergyWeightedSmooth ε (δ k) (χ j) c.f c.H c.F
    let W : ℕ → ℝ := fun j => PParabolic.Equation.LocalEnergy.Weak.obstacleEnergyWeighted ε (χ j) c.f c.H c.F
    have hLevel (j : ℕ) : Filter.Tendsto (V j) Filter.atTop (𝓝 (W j)) := by
      dsimp [V, W]
      have hcast : Filter.Tendsto (fun k : ℕ => (k : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, δ, Function.comp_def] using
        (PParabolic.Equation.LocalEnergy.Weak.obstacle_energy_level_removal p c.f c.H c.F
        c.f2 c.compactf c.Hp c.Fdual a hdata.nonneg c.range ε hε
        (χ j) (hχcut j).1 (hχcut j).2.1).comp hcast
    have hweightedEq (j : ℕ) : W j =
        PParabolic.Equation.LocalEnergy.Weak.terminalOriginalWeighted p D b R ε (χ j) u G := by
      exact obstacle_energy_weighted_transfer p D b R a ε u G c
        (χ j) (hχcut j) hε
    have hTerminal : Filter.Tendsto W Filter.atTop
        (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G)) := by
      have heq : W =ᶠ[Filter.atTop]
          fun j => PParabolic.Equation.LocalEnergy.Weak.terminalOriginalWeighted p D b R ε (χ j) u G :=
        Filter.Eventually.of_forall hweightedEq
      exact hterminal.congr' heq.symm
    obtain ⟨ψ, hψSupport, hψCap, hψlimit⟩ :=
      PParabolic.Equation.LocalEnergy.Weak.obstacle_energy_diagonal U c.f c.F C a
        (PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G) φ V W hSupport hCap hRadius hLevel hTerminal
    have hweakLimit : Filter.Tendsto
        (fun j => ∫ z in U,
          Equation.LocalEnergy.Weak.weakIntegrand p u G (ψ j).val z)
        Filter.atTop (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G)) := by
      have heq : (fun j => ∫ z in U,
          Equation.LocalEnergy.Weak.weakIntegrand p u G (ψ j).val z) =ᶠ[Filter.atTop]
          fun j => PParabolic.Equation.LocalEnergy.Weak.obstacleEnergyPairing c.f c.F (ψ j).val := by
        filter_upwards with j
        exact obstacle_energy_pairing_transfer p D b R a ε u G c C hCU hCB
          (ψ j) (hψSupport j)
      exact hψlimit.congr' heq.symm
    refine ⟨C, ψ, hC, hCU, hψSupport, hψCap, ?_, ?_, hweakLimit⟩
    · intro j
      exact hsourceBound (ψ j) (hψCap j)
    · exact PParabolic.Equation.LocalEnergy.Weak.obstacle_energy_truncation_gradient
        p D b a u G hdata ε hε T hTR.1
  let R : ℕ → ℝ := fun m => b + (m : ℝ) + 1
  have hcover : (⋃ m : ℕ, Ioo b (R m)) = Ioi b := by
    ext T
    simp only [mem_iUnion, R, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨m, hbT, hTR⟩
      exact hbT
    · intro hbT
      obtain ⟨m, hm⟩ := exists_nat_gt (T - b)
      exact ⟨m, hbT, by nlinarith⟩
  have hlocalAll (m : ℕ) : ∀ᵐ T ∂volume.restrict (Ioo b (R m)),
      ∃ (C : Set (Space n × ℝ))
        (φ : ℕ → Analysis.smoothTestSubmodule U),
        IsCompact C ∧ C ⊆ U ∧
        (∀ j, tsupport (φ j).val ⊆ C) ∧
        (∀ j z, 0 ≤ (φ j).val z ∧ (φ j).val z ≤ a) ∧
        (∀ j, 0 ≤ ∫ z : U, (φ j).val z.val ∂μ ∧
          (∫ z : U, (φ j).val z.val ∂μ) ≤ a * (μ (Subtype.val ⁻¹' K)).toReal) ∧
        (∀ᵐ t ∂volume.restrict (Ioo b T),
          FunctionSpaces.HasWeakGradientOn D.carrier
            (fun x => max (u (x, t) - ε) 0)
            (fun x i => if ε < u (x, t) then G (x, t) i else 0)) ∧
        Filter.Tendsto (fun j => ∫ z in U,
          Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z)
          Filter.atTop (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G)) :=
    hlocal (R m) (by dsimp [R]; linarith)
  change ∀ᵐ T ∂volume.restrict (Ioi b), _
  rw [← hcover, ae_restrict_iUnion_iff]
  intro m
  exact hlocalAll m

/-- from the supplied local data and signed source identity, construct common- compact capped smooth
tests whose actual weak pairings converge to the positive-truncation energy. -/
theorem obstacle_energy_test_regularization_of_data
    {n : ℕ} (p : Exponent) (D : GeneralReference.ReferenceDomain n)
    (b a : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (μ : Measure (GeneralReference.continuation D b)) (K : Set (Space n × ℝ))
    (hdata : ObstacleEnergyData p D b a u G)
    (hsource :
      μ Set.univ = μ (Subtype.val ⁻¹' K) ∧
      μ (Subtype.val ⁻¹' K) < ⊤ ∧
      ∀ φ : Analysis.smoothTestSubmodule (GeneralReference.continuation D b),
        Integrable (Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
          (volume.restrict (GeneralReference.continuation D b)) ∧
        (∫ z in GeneralReference.continuation D b,
          Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
          ∫ z : GeneralReference.continuation D b, φ.val z.val ∂μ) :
    ∀ ε : ℝ, 0 < ε → ∀ᵐ T ∂volume.restrict (Ioi b),
      ∃ (C : Set (Space n × ℝ))
        (φ : ℕ → Analysis.smoothTestSubmodule (GeneralReference.continuation D b)),
        IsCompact C ∧ C ⊆ GeneralReference.continuation D b ∧
        (∀ j, tsupport (φ j).val ⊆ C) ∧
        (∀ j z, 0 ≤ (φ j).val z ∧ (φ j).val z ≤ a) ∧
        (∀ j,
          0 ≤ ∫ z : GeneralReference.continuation D b, (φ j).val z.val ∂μ ∧
          (∫ z : GeneralReference.continuation D b, (φ j).val z.val ∂μ) ≤
            a * (μ (Subtype.val ⁻¹' K)).toReal) ∧
        (∀ᵐ t ∂volume.restrict (Ioo b T),
          FunctionSpaces.HasWeakGradientOn D.carrier
            (fun x => max (u (x, t) - ε) 0)
            (fun x i => if ε < u (x, t) then G (x, t) i else 0)) ∧
        Filter.Tendsto (fun j => ∫ z in GeneralReference.continuation D b,
          Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z)
          Filter.atTop (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G)) := by
  classical
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  have hμfinite : μ Set.univ < ⊤ := by
    rw [hsource.1]
    exact hsource.2.1
  let hfiniteInst : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hsourceBound
      (φ : Analysis.smoothTestSubmodule U)
      (hφ : ∀ z, 0 ≤ φ.val z ∧ φ.val z ≤ a) :
      0 ≤ ∫ z : U, φ.val z.val ∂μ ∧
        (∫ z : U, φ.val z.val ∂μ) ≤ a * (μ (Subtype.val ⁻¹' K)).toReal := by
    have hmeas : AEStronglyMeasurable (fun z : U => φ.val z.val) μ :=
      (φ.property.1.continuous.comp continuous_subtype_val).aestronglyMeasurable
    have hlow : (fun _ : U => 0) ≤ᵐ[μ] fun z => φ.val z.val :=
      Filter.Eventually.of_forall fun z => (hφ z.val).1
    have hupper : (fun z : U => φ.val z.val) ≤ᵐ[μ] fun _ => a :=
      Filter.Eventually.of_forall fun z => (hφ z.val).2
    have hzero : Integrable (fun _ : U => (0 : ℝ)) μ :=
      (integrable_const_iff).2 (Or.inl rfl)
    have hconst : Integrable (fun _ : U => a) μ :=
      (integrable_const_iff).2 (Or.inr hfiniteInst)
    have hφintegrable : Integrable (fun z : U => φ.val z.val) μ :=
      integrable_of_le_of_le hmeas hlow hupper hzero hconst
    have hnonneg : 0 ≤ ∫ z : U, φ.val z.val ∂μ := integral_nonneg_of_ae hlow
    have hupperIntegral := integral_mono_ae hφintegrable hconst hupper
    have hconstIntegral : (∫ z : U, a ∂μ) = a * (μ Set.univ).toReal := by
      rw [integral_const]
      simp [Measure.real, smul_eq_mul, mul_comm]
    refine ⟨hnonneg, ?_⟩
    calc
      (∫ z : U, φ.val z.val ∂μ) ≤ ∫ z : U, a ∂μ := hupperIntegral
      _ = a * (μ Set.univ).toReal := hconstIntegral
      _ = a * (μ (Subtype.val ⁻¹' K)).toReal := by rw [hsource.1]
  exact obstacle_energy_goal_of_data p D b a u G hdata μ K hsourceBound

/-- fixed-obstacle instantiation of the assembly. The full checked obstacle witnesses and their
regularization goal are returned together, so consumers share the same `a`, `u`, `G`, `μ`, and
`K` at every level and horizon. -/
theorem obstacle_energy_test_regularization
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (D : GeneralReference.ReferenceDomain n) (b : ℝ)
    (ψ : GeneralReference.ObstacleDatum D b) :
    let U : Set (Space n × ℝ) := GeneralReference.continuation D b
    let K : Set (Space n × ℝ) := tsupport ψ.function
    let μ : Measure U := GeneralReference.obstacleMeasure hn p hp D b ψ
    ∃ a : ℝ, 0 ≤ a ∧ (∀ y, ψ.function y ≤ a) ∧
      ∃ u : Space n × ℝ → ℝ, ∃ G : Space n × ℝ → HilbertVec n,
        (∀ z : U, (u z.val : EReal) = GeneralReference.balayage p D b ψ z) ∧
        IsWeakSupersolution p U u ∧
        (∀ z : U, 0 ≤ u z.val ∧ u z.val ≤ a) ∧
        (∃ δ : ℝ, 0 < δ ∧
          ∀ x ∈ D.carrier, ∀ t ∈ Ioo b (b + δ), u (x, t) = 0) ∧
        (∀ ε : ℝ, 0 < ε →
          ∃ N : Set (Space n), IsOpen N ∧ frontier D.carrier ⊆ N ∧
            (∀ x ∈ D.carrier, x ∈ N → ∀ t, b < t →
              max (u (x, t) - ε) 0 = 0) ∧
            ∀ T : ℝ, b < T →
              ∃ w : ℝ → FunctionSpaces.ZeroTraceClass p D.geometry.1,
                MemLp w p.q (volume.restrict (Ioo b T)) ∧
                ∀ᵐ t ∂volume.restrict (Ioo b T),
                  ((w t).val.fst : Space n → ℝ) =ᵐ[
                    FunctionSpaces.spatialMeasure D.carrier]
                    fun x => max (u (x, t) - ε) 0) ∧
        Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
        (∀ φ : Analysis.smoothTestSubmodule U,
          Integrable (Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val)
            (volume.restrict U) ∧
          (∫ z in U, Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) =
            ∫ z : U, φ.val z.val ∂μ) ∧
        μ.support ⊆ {z : U | z.val ∈ K} ∧
        μ Set.univ = μ (Subtype.val ⁻¹' K) ∧
        μ (Subtype.val ⁻¹' K) < ⊤ ∧
        (∀ ε : ℝ, 0 < ε → ∀ᵐ T ∂volume.restrict (Ioi b),
          ∃ (C : Set (Space n × ℝ))
            (φ : ℕ → Analysis.smoothTestSubmodule U),
            IsCompact C ∧ C ⊆ U ∧
            (∀ j, tsupport (φ j).val ⊆ C) ∧
            (∀ j z, 0 ≤ (φ j).val z ∧ (φ j).val z ≤ a) ∧
            (∀ j,
              0 ≤ ∫ z : U, (φ j).val z.val ∂μ ∧
              (∫ z : U, (φ j).val z.val ∂μ) ≤
                a * (μ (Subtype.val ⁻¹' K)).toReal) ∧
            (∀ᵐ t ∂volume.restrict (Ioo b T),
              FunctionSpaces.HasWeakGradientOn D.carrier
                (fun x => max (u (x, t) - ε) 0)
                (fun x i => if ε < u (x, t) then G (x, t) i else 0)) ∧
            Filter.Tendsto (fun j => ∫ z in U,
              Equation.LocalEnergy.Weak.weakIntegrand p u G (φ j).val z)
              Filter.atTop (𝓝 (PParabolic.Regularity.LocalEnergy.terminalTruncationEnergy p D b ε T u G))) := by
  classical
  dsimp only
  let U : Set (Space n × ℝ) := GeneralReference.continuation D b
  let K : Set (Space n × ℝ) := tsupport ψ.function
  let μ : Measure U := GeneralReference.obstacleMeasure hn p hp D b ψ
  obtain ⟨a, ha, hψa, u, G, hucoe, hweak, hbound, hinitial, htrunc,
      hgradient, hidentity, hsupport, hmass, hfinite⟩ :=
    obstacle_energy_test_regularization_fixed_data hn p hp D b ψ
  have hdata : ObstacleEnergyData p D b a u G := by
    refine ⟨ha, hweak, ?_, hgradient, hinitial, ?_⟩
    · intro z hz
      exact hbound ⟨z, hz⟩
    · intro η hη
      obtain ⟨N, hNopen, hfront, hzero, _hprofiles⟩ := htrunc η hη
      refine ⟨N, hNopen, hfront, ?_⟩
      intro x hx hNx t hbt
      have hmax := hzero x hx hNx t hbt
      have hle : u (x, t) - η ≤ max (u (x, t) - η) 0 := le_max_left _ _
      rw [hmax] at hle
      linarith
  have hsourceBound
      (φ : Analysis.smoothTestSubmodule U)
      (hφ : ∀ z, 0 ≤ φ.val z ∧ φ.val z ≤ a) :
      0 ≤ ∫ z : U, φ.val z.val ∂μ ∧
        (∫ z : U, φ.val z.val ∂μ) ≤ a * (μ (Subtype.val ⁻¹' K)).toReal := by
    have hcap := obstacle_energy_test_regularization_capped_source_bound
      hn p hp D b ψ a φ hφ
    dsimp only at hcap
    exact ⟨integral_nonneg_of_ae
      (Filter.Eventually.of_forall fun z => (hφ z.val).1), hcap.2⟩
  have hgoal := obstacle_energy_goal_of_data p D b a u G hdata μ K hsourceBound
  refine ⟨a, ha, hψa, u, G, hucoe, hweak, hbound, hinitial, htrunc,
    hgradient, hidentity, hsupport, hmass, hfinite, hgoal⟩

end PParabolic.GeneralReference
