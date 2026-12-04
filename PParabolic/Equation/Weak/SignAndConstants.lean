/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.OpenDomain

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison
open LocalEnergy.Weak in
theorem _root_.PParabolic.Equation.Internal.Comparison.coherentSpatialGradient_neg {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) :
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (fun z => -u z) (fun z => -G z) := by
  refine ⟨hG.1.neg, ?_⟩
  intro D hD b c hbc hcomp hsub
  have he := hG.2 D hD b c hbc hcomp hsub
  refine ⟨he.value_memLp.neg, he.gradient_memLp.neg, ?_⟩
  filter_upwards [he.weakGradient] with t ht
  simpa only [neg_one_smul, PiLp.neg_apply] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1 : ℝ) ht

theorem _root_.PParabolic.Equation.Internal.Comparison.localBochnerSobolev_neg {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U (fun z => -u z) := by
  refine ⟨hu.1.neg, ?_⟩
  intro D hD b c hbc hcomp hsub
  obtain ⟨v, hv, hvu⟩ := hu.2 D hD b c hbc hcomp hsub
  refine ⟨-v, hv.neg, ?_⟩
  filter_upwards [hvu] with t ht
  filter_upwards [Lp.coeFn_neg (v t).val.fst, ht] with x hx hxt
  exact hx.trans (congrArg Neg.neg hxt)

open LocalEnergy.Weak in
theorem _root_.PParabolic.Equation.Internal.Comparison.weakIntegrand_neg_value_gradient {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (φ : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -u z) (fun z => -G z) φ z =
      -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z := by
  simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.pFlux, norm_neg, smul_neg, inner_neg_left, neg_neg]
  ring

open LocalEnergy.Weak in
theorem _root_.PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.IsWeakSupersolution p U u ↔ PParabolic.IsWeakSubsolution p U (fun z => -u z) := by
  have forward (v : PParabolic.Space n × ℝ → ℝ) (hv : PParabolic.IsWeakSupersolution p U v) :
      PParabolic.IsWeakSubsolution p U (fun z => -v z) := by
    obtain ⟨G, hG, he⟩ := hv.2
    refine ⟨PParabolic.Equation.Internal.Comparison.localBochnerSobolev_neg hv.1, -G, PParabolic.Equation.Internal.Comparison.coherentSpatialGradient_neg hG, ?_⟩
    intro φ hφ
    simp_rw [show -G = (fun z => -G z) from rfl, PParabolic.Equation.Internal.Comparison.weakIntegrand_neg_value_gradient]
    rw [integral_neg]
    exact neg_nonpos.mpr (he φ hφ)
  refine ⟨forward u, ?_⟩
  intro hu
  obtain ⟨G, hG, he⟩ := hu.2
  have hv := PParabolic.Equation.Internal.Comparison.localBochnerSobolev_neg hu.1
  have hg := PParabolic.Equation.Internal.Comparison.coherentSpatialGradient_neg hG
  simp only [neg_neg] at hv hg
  refine ⟨hv, -G, hg, ?_⟩
  intro φ hφ
  have hn := neg_nonneg.mpr (he φ hφ)
  rw [← integral_neg] at hn
  simp_rw [← PParabolic.Equation.Internal.Comparison.weakIntegrand_neg_value_gradient] at hn
  simp only [neg_neg] at hn
  exact hn

open LocalEnergy.Weak in
theorem _root_.PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder {n : ℕ} {D : Set (PParabolic.Space n)}
    {b T : ℝ} (hbt : b < T) (hc : IsCompact (closure (PParabolic.spaceTimeCylinder D b T))) :
    Bornology.IsBounded D := by
  obtain ⟨t, ht⟩ := exists_between hbt
  exact (hc.image continuous_fst).isBounded.subset (fun x hx =>
    ⟨(x,t), subset_closure ⟨hx, ht⟩, rfl⟩)

open LocalEnergy.Weak in
theorem _root_.PParabolic.Equation.Internal.Comparison.constant_energy {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : Bornology.IsBounded D) (b T c : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun _ => c) (fun _ => 0) := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T))))
  exact ⟨memLp_const c, MemLp.zero, Eventually.of_forall (fun _ => PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D c)⟩

open LocalEnergy.Weak in
theorem _root_.PParabolic.Equation.Internal.Comparison.constant_parabolic {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (c : ℝ) :
    PParabolic.IsPParabolic p U (fun _ => c) := by
  have henergy (D : Set (PParabolic.Space n)) (b T : ℝ) (hbt : b < T)
      (hc : IsCompact (closure (PParabolic.spaceTimeCylinder D b T))) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun _ => c) (fun _ => 0) :=
    PParabolic.Equation.Internal.Comparison.constant_energy p (PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hbt hc) b T c
  refine ⟨continuousOn_const, ⟨aestronglyMeasurable_const, ?_⟩,
    (fun _ => 0), ⟨aestronglyMeasurable_const, ?_⟩, ?_⟩
  · intro D hD b T hbt hc _hsub
    obtain ⟨v, hv, he⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := (henergy D b T hbt hc)) hD
      (PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hbt hc))
    exact ⟨v, hv, he.mono (fun _ h => h.1)⟩
  · intro D _hD b T hbt hc _hsub
    exact henergy D b T hbt hc
  · intro φ
    have hzero (y : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand (n := n) p (fun _ => c) (fun _ => 0) φ y =
        -c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y := by
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.pFlux_zero, inner_zero_left, add_zero]
    have hder : Integrable (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (n := n) φ.val) (volume.prod volume) :=
      (memLp_one_iff_integrable).mp
        (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 1 (volume.prod volume))
    have hi : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand (n := n) p (fun _ => c) (fun _ => 0) φ)
        (volume.prod volume) := by
      change Integrable (fun y => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand (n := n) p (fun _ => c) (fun _ => 0) φ y) _
      simp_rw [hzero]
      exact hder.const_mul (-c)
    have hfull : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand (n := n) p (fun _ => c) (fun _ => 0) φ y
        ∂(volume.prod volume)) = 0 := by
      rw [integral_prod _ hi]
      have he (x : PParabolic.Space n) : (∫ t, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand (n := n) p (fun _ => c) (fun _ => 0) φ (x,t)) = 0 := by
        have hd : PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep 0 c c = (fun _ : PParabolic.Space n × ℝ => c) := by
          funext y
          by_cases hy : y.2 ∈ Iic (0 : ℝ)
          · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep, sub_self, indicator_of_mem hy, add_zero]
          · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.downwardStep, sub_self, indicator_of_notMem hy, add_zero]
        simpa only [hd, sub_self, neg_zero, zero_mul, hzero] using
          PParabolic.Equation.Internal.LocalEnergy.Weak.integral_downwardStep_time_derivative φ.property.1 φ.property.2.1 0 c c x
      simp only [he, integral_zero]
    have hv : (volume : Measure (PParabolic.Space n × ℝ)) = volume.prod volume := rfl
    rw [hv]
    calc
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand (n := n) p (fun _ => c) (fun _ => 0) φ y ∂(volume.prod volume) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p (fun _ => c) (fun _ => 0) φ (y := y)
          (fun hm => hy (φ.property.2.2 hm))
      _ = 0 := hfull
end Wiener.Comparison


namespace PParabolic.IsWeakSolution

/-- The weak equation gives the corresponding weak supersolution inequality. -/
theorem isWeakSupersolution {n : ℕ} (p : PParabolic.Exponent)
    (V : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p V u) :
    PParabolic.IsWeakSupersolution p V u := by
  rcases hu with ⟨hlocal, ⟨G, hG, heq⟩⟩
  refine ⟨hlocal, G, hG, ?_⟩
  intro φ hφ
  rw [heq φ]

/-- The weak equation gives the corresponding weak subsolution inequality. -/
theorem isWeakSubsolution {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (h : PParabolic.IsWeakSolution p U u) : PParabolic.IsWeakSubsolution p U u := by
  obtain ⟨hLocal, G, hG, heq⟩ := h
  exact ⟨hLocal, G, hG, fun φ _ => (heq φ).le⟩

end PParabolic.IsWeakSolution
