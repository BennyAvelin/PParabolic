/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.GraphCarrier
public import PParabolic.FunctionSpaces.Sobolev.Periodic.MetricHaar

@[expose] public section

open MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Periodic

private theorem contDiff_sub_translate {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {φ : FlatTorus n ℓ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ quotient ℓ))
    (y : FlatTorus n ℓ) :
    ContDiff ℝ (⊤ : ℕ∞) ((fun z => φ (z - y)) ∘ quotient ℓ) := by
  let a := chartRep ℓ y
  have hq (x : Space n) : quotient ℓ (x - a) = quotient ℓ x - y := by
    funext i
    change (x i - a i : AddCircle ℓ) = (x i : AddCircle ℓ) - y i
    have hy : (a i : AddCircle ℓ) = y i := by
      simpa [a, quotient] using congrFun (quotient_chartRep ℓ y) i
    rw [hy]
  have hfun : ((fun z => φ (z - y)) ∘ quotient ℓ) =
      (φ ∘ quotient ℓ) ∘ fun x : Space n => x - a := by
    funext x
    change φ (quotient ℓ x - y) = φ (quotient ℓ (x - a))
    exact congrArg φ (hq x).symm
  rw [hfun]
  exact hφ.comp (by fun_prop)

private theorem periodicGradient_sub_translate {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {φ : FlatTorus n ℓ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ quotient ℓ))
    (y : FlatTorus n ℓ) :
    periodicGradient ℓ (fun z => φ (z - y)) = fun z => periodicGradient ℓ φ (z - y) := by
  let a := chartRep ℓ y
  let ψ : FlatTorus n ℓ → ℝ := fun z => φ (z - y)
  have hq (x : Space n) : quotient ℓ (x - a) = quotient ℓ x - y := by
    funext i
    change (x i - a i : AddCircle ℓ) = (x i : AddCircle ℓ) - y i
    have hy : (a i : AddCircle ℓ) = y i := by
      simpa [a, quotient] using congrFun (quotient_chartRep ℓ y) i
    rw [hy]
  have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space n => x - a) := by fun_prop
  have hψlift := contDiff_sub_translate hφ y
  have hderiv (x : Space n) (i : Fin n) :
      fderiv ℝ (ψ ∘ quotient ℓ) x (basisVec i) =
        fderiv ℝ (φ ∘ quotient ℓ) (x - a) (basisVec i) := by
    have hfun : (ψ ∘ quotient ℓ) = (fun x : Space n => (φ ∘ quotient ℓ) (x + -a)) := by
      funext z
      change ψ (quotient ℓ z) = φ (quotient ℓ (z + -a))
      exact congrArg φ (hq z).symm
    rw [hfun]
    rw [fderiv_comp_add_right]
    rfl
  funext z
  have hx := periodicGradient_pullback hψlift (chartRep ℓ z)
  have hy := periodicGradient_pullback hφ (chartRep ℓ z - a)
  rw [quotient_chartRep ℓ z] at hx
  have hqz : quotient ℓ (chartRep ℓ z - a) = z - y := by
    simpa only [quotient_chartRep] using hq (chartRep ℓ z)
  rw [hqz] at hy
  apply PiLp.ext
  intro i
  have hxi := congrArg (fun w : HilbertVec n => w i) hx
  have hyi := congrArg (fun w : HilbertVec n => w i) hy
  calc
    periodicGradient ℓ ψ z i = fderiv ℝ (ψ ∘ quotient ℓ) (chartRep ℓ z) (basisVec i) := by
      simpa using hxi
    _ = fderiv ℝ (φ ∘ quotient ℓ) (chartRep ℓ z - a) (basisVec i) := hderiv _ _
    _ = periodicGradient ℓ φ (z - y) i := by simpa using hyi.symm

theorem exists_graph_translate {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (u : Graph n ℓ p) (y : FlatTorus n ℓ) :
    ∃ v : Graph n ℓ p,
      (value v : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ] (fun z => value u (z + y)) ∧
      (gradient v : FlatTorus n ℓ → HilbertVec n) =ᵐ[torusVolume n ℓ]
        (fun z => gradient u (z + y)) ∧
      (value2 v : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ] fun z => value2 u (z + y) := by
  let τ : FlatTorus n ℓ → FlatTorus n ℓ := fun z => z + y
  let hτ := measurePreserving_add_torus y
  let a : ValueLp n ℓ p := Lp.compMeasurePreserving τ hτ (value u)
  let b : GradientLp n ℓ p := Lp.compMeasurePreserving τ hτ (gradient u)
  let c : ValueL2 n ℓ := Lp.compMeasurePreserving τ hτ (value2 u)
  have ha : (a : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
      (fun z => value u (z + y)) := by
    simpa [a, τ, Function.comp_def] using Lp.coeFn_compMeasurePreserving (value u) hτ
  have hb : (b : FlatTorus n ℓ → HilbertVec n) =ᵐ[torusVolume n ℓ]
      (fun z => gradient u (z + y)) := by
    simpa [b, τ, Function.comp_def] using Lp.coeFn_compMeasurePreserving (gradient u) hτ
  have hc : (c : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ]
      (fun z => value2 u (z + y)) := by
    simpa [c, τ, Function.comp_def] using Lp.coeFn_compMeasurePreserving (value2 u) hτ
  have hac : (a : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ] c := by
    exact ha.trans ((hτ.quasiMeasurePreserving.ae_eq u.property.1).trans hc.symm)
  have hweak : IsPeriodicWeakGradient (a : FlatTorus n ℓ → ℝ)
      (b : FlatTorus n ℓ → HilbertVec n) := by
    intro φ hφ i
    let ψ : FlatTorus n ℓ → ℝ := fun z => φ (z - y)
    have hψ : ContDiff ℝ (⊤ : ℕ∞) (ψ ∘ quotient ℓ) := by
      exact contDiff_sub_translate hφ y
    have hgradShift : ∀ z, periodicGradient ℓ ψ (z + y) = periodicGradient ℓ φ z := by
      intro z
      rw [periodicGradient_sub_translate hφ y]
      simp only [add_sub_cancel_right]
    have hshiftValue (z : FlatTorus n ℓ) : ψ (z + y) = φ z := by
      simp [ψ]
    have hmp := hτ
    have hemb : MeasurableEmbedding τ := (Homeomorph.addRight y).measurableEmbedding
    have hleft :
        (∫ z, value u (z + y) * periodicGradient ℓ φ z i ∂torusVolume n ℓ) =
          ∫ z, value u z * periodicGradient ℓ ψ z i ∂torusVolume n ℓ := by
      calc
        _ = ∫ z, (fun x : FlatTorus n ℓ =>
            (value u x * periodicGradient ℓ ψ x i : ℝ)) (τ z)
            ∂torusVolume n ℓ := by
          apply integral_congr_ae
          filter_upwards with z
          change value u (z + y) * periodicGradient ℓ φ z i =
            value u (τ z) * periodicGradient ℓ ψ (τ z) i
          rw [← hgradShift]
        _ = _ := hmp.integral_comp hemb
          (fun z : FlatTorus n ℓ =>
            (value u z * periodicGradient ℓ ψ z i : ℝ))
    have hright :
        (∫ z, gradient u (z + y) i * φ z ∂torusVolume n ℓ) =
          ∫ z, gradient u z i * ψ z ∂torusVolume n ℓ := by
      calc
        _ = ∫ z, (fun x : FlatTorus n ℓ => (gradient u x i * ψ x : ℝ)) (τ z)
            ∂torusVolume n ℓ := by
          apply integral_congr_ae
          filter_upwards with z
          change gradient u (z + y) i * φ z = gradient u (τ z) i * ψ (τ z)
          rw [← hshiftValue]
        _ = _ := hmp.integral_comp hemb
          (fun z : FlatTorus n ℓ => (gradient u z i * ψ z : ℝ))
    calc
      (∫ z, a z * periodicGradient ℓ φ z i ∂torusVolume n ℓ) =
          ∫ z, value u (z + y) * periodicGradient ℓ φ z i ∂torusVolume n ℓ := by
        apply integral_congr_ae
        filter_upwards [ha] with z hz
        rw [hz]
      _ = ∫ z, value u z * periodicGradient ℓ ψ z i ∂torusVolume n ℓ := hleft
      _ = -(∫ z, gradient u z i * ψ z ∂torusVolume n ℓ) := u.property.2 ψ hψ i
      _ = -(∫ z, gradient u (z + y) i * φ z ∂torusVolume n ℓ) := by rw [hright]
      _ = -(∫ z, b z i * φ z ∂torusVolume n ℓ) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hb] with z hz
        rw [hz]
  let w : GraphProduct n ℓ p := WithLp.toLp 1 (a, WithLp.toLp 1 (b, c))
  have hw : GraphConditions w := by
    change (a : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ] c ∧
      IsPeriodicWeakGradient a b
    exact ⟨hac, hweak⟩
  let v : Graph n ℓ p := ⟨w, hw⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · exact ha
  · exact hb
  · exact hc

end PParabolic.FunctionSpaces.Internal.Periodic
