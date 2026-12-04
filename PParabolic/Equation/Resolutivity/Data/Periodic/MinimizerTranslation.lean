/- ----------------------------------------------------------------------------
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-----------------------------------------------------------------------------/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.EulerComparison
public import PParabolic.FunctionSpaces.Sobolev.Periodic.GraphTranslation

@[expose] public section

open MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic

theorem energy_translate {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (lam : ℝ) (y : FlatTorus n ℓ) {g gY : ValueL2 n ℓ} {u uY : Graph n ℓ p}
    (hg : (gY : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ] (fun z => g (z + y)))
    (hu : (value2 uY : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
      (fun z => value2 u (z + y)))
    (hgrad : (gradient uY : FlatTorus n ℓ → HilbertVec n) =ᵐ[torusVolume n ℓ]
      (fun z => gradient u (z + y))) :
    energy lam gY uY = energy lam g u := by
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  let τ : FlatTorus n ℓ → FlatTorus n ℓ := fun z => z + y
  let hτ := measurePreserving_add_torus y
  have hemb : MeasurableEmbedding τ := (Homeomorph.addRight y).measurableEmbedding
  have hres :
      (∫ z, |value2 uY z - gY z| ^ (2 : ℕ) ∂μ) =
        ∫ z, |value2 u z - g z| ^ (2 : ℕ) ∂μ := by
    calc
      _ = ∫ z, |value2 u (τ z) - g (τ z)| ^ (2 : ℕ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hu, hg] with z huz hgz
        simp [τ, huz, hgz]
      _ = _ := by
        simpa [τ, Function.comp_def] using
          hτ.integral_comp hemb (fun z => |value2 u z - g z| ^ (2 : ℕ))
  have hgradEnergy :
      (∫ z, ‖gradient uY z‖ ^ p.val ∂μ) =
        ∫ z, ‖gradient u z‖ ^ p.val ∂μ := by
    calc
      _ = ∫ z, ‖gradient u (τ z)‖ ^ p.val ∂μ := by
        apply integral_congr_ae
        filter_upwards [hgrad] with z hz
        simp [τ, hz]
      _ = _ := by
        simpa [τ, Function.comp_def] using
          hτ.integral_comp hemb (fun z => ‖gradient u z‖ ^ p.val)
  rw [energy, energy, hres, hgradEnergy]

set_option maxHeartbeats 800000 in
theorem torus_minimizer_translate {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    {lam : ℝ} {g gY : ValueL2 n ℓ} {u : Graph n ℓ p} (hu : Minimizes lam g u)
    (y : FlatTorus n ℓ)
    (hg : (gY : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ] (fun z => g (z + y))) :
    ∃ uY : Graph n ℓ p, Minimizes lam gY uY ∧
      (value2 uY : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ] (fun z => value2 u (z + y)) ∧
      (gradient uY : FlatTorus n ℓ → HilbertVec n) =ᵐ[torusVolume n ℓ]
        (fun z => gradient u (z + y)) := by
  obtain ⟨uY, _, huGrad, huValue⟩ := exists_graph_translate u y
  have huEnergy : energy lam gY uY = energy lam g u :=
    energy_translate lam y hg huValue huGrad
  refine ⟨uY, ?_, huValue, huGrad⟩
  intro vY
  obtain ⟨vBack, _, hvBackGrad, hvBackValue⟩ := exists_graph_translate vY (-y)
  have hgBack : (g : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
      (fun z => gY (z + -y)) := by
    have hcomp :=
      (measurePreserving_add_torus (-y)).quasiMeasurePreserving.ae_eq hg
    filter_upwards [hcomp] with z hz
    simpa [add_assoc] using hz.symm
  have hvBackEnergy : energy lam g vBack = energy lam gY vY :=
    energy_translate lam (-y) hgBack hvBackValue hvBackGrad
  rw [huEnergy]
  calc
    energy lam g u ≤ energy lam g vBack := hu vBack
    _ = energy lam gY vY := hvBackEnergy

theorem torus_minimizer_translation_bound {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    {lam c : ℝ} (hlam : 0 < lam) {g : ValueL2 n ℓ} {u : Graph n ℓ p}
    (hu : Minimizes lam g u) (y : FlatTorus n ℓ)
    (hdata : ∀ᵐ z ∂torusVolume n ℓ, |g (z + y) - g z| ≤ c) :
    ∀ᵐ z ∂torusVolume n ℓ, |value2 u (z + y) - value2 u z| ≤ c := by
  let τ : FlatTorus n ℓ → FlatTorus n ℓ := fun z => z + y
  let hτ := measurePreserving_add_torus y
  let gY : ValueL2 n ℓ := Lp.compMeasurePreserving τ hτ g
  have hgY : (gY : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
      (fun z => g (z + y)) := by
    simpa [gY, τ, Function.comp_def] using Lp.coeFn_compMeasurePreserving g hτ
  obtain ⟨uY, huY, huValue, _⟩ := torus_minimizer_translate hu y hgY
  have hEuler := torus_euler_of_minimizes hu
  have hEulerY := torus_euler_of_minimizes huY
  have hdataY : ∀ᵐ z ∂torusVolume n ℓ, |gY z - g z| ≤ c := by
    filter_upwards [hgY, hdata] with z hgz hdz
    simpa [hgz] using hdz
  have hcmp := torus_euler_contraction hlam hEulerY hEuler hdataY
  filter_upwards [hcmp, huValue] with z hcmpz huz
  simpa [huz] using hcmpz

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
