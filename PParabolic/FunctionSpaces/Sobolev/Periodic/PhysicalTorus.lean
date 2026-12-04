/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Euclidean
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory Set

namespace PParabolic.FunctionSpaces.Internal.Periodic

abbrev FlatTorus (n : ℕ) (ℓ : ℝ) := Fin n → AddCircle ℓ

def quotient {n : ℕ} (ℓ : ℝ) (x : Space n) : FlatTorus n ℓ :=
  fun i => (x i : AddCircle ℓ)

def cell {n : ℕ} (ℓ : ℝ) (c : Space n) : Set (Space n) :=
  {x | ∀ i, x i ∈ Ioc (c i - ℓ / 2) (c i + ℓ / 2)}

def cube {n : ℕ} (ℓ : ℝ) (c : Space n) : Set (Space n) :=
  {x | ∀ i, x i ∈ Ioo (c i - ℓ / 2) (c i + ℓ / 2)}

noncomputable def chartRep {n : ℕ} (ℓ : ℝ) [Fact (0 < ℓ)] (z : FlatTorus n ℓ) : Space n :=
  fun i => (AddCircle.equivIoc ℓ (-(ℓ / 2)) (z i)).1

noncomputable abbrev torusVolume (n : ℕ) (ℓ : ℝ) [Fact (0 < ℓ)] : Measure (FlatTorus n ℓ) :=
  volume

theorem measurePreserving_quotient_cell {n : ℕ} (ℓ : ℝ) [Fact (0 < ℓ)] (c : Space n) :
    MeasurePreserving (quotient ℓ) (volume.restrict (cell ℓ c)) (torusVolume n ℓ) := by
  let μ : Fin n → Measure ℝ := fun i => volume.restrict (Ioc (c i - ℓ / 2) (c i + ℓ / 2))
  have hsource : volume.restrict (cell ℓ c) = Measure.pi μ := by
    rw [volume_pi]
    have hcell : cell ℓ c = Set.univ.pi (fun i => Ioc (c i - ℓ / 2) (c i + ℓ / 2)) := by
      ext x
      simp [cell]
    rw [hcell]
    simpa [μ] using Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ))
      (fun i => Ioc (c i - ℓ / 2) (c i + ℓ / 2))
  have hcoord (i : Fin n) :
      MeasurePreserving (fun x : ℝ => (x : AddCircle ℓ)) (μ i) (volume : Measure (AddCircle ℓ)) := by
    have hInt : c i - ℓ / 2 + ℓ = c i + ℓ / 2 := by ring
    simpa only [μ, hInt] using AddCircle.measurePreserving_mk ℓ (c i - ℓ / 2)
  have hpi := measurePreserving_pi μ (fun _ : Fin n => (volume : Measure (AddCircle ℓ))) hcoord
  refine ⟨hpi.measurable, ?_⟩
  change Measure.map (fun x i => (x i : AddCircle ℓ)) (volume.restrict (cell ℓ c)) = volume
  rw [hsource]
  exact hpi.map_eq

theorem torusVolume_univ {n : ℕ} (ℓ : ℝ) [Fact (0 < ℓ)] :
    torusVolume n ℓ univ = ENNReal.ofReal (ℓ ^ n) := by
  rw [torusVolume, volume_pi, Measure.pi_univ]
  rw [AddCircle.measure_univ]
  calc
    (∏ _i : Fin n, ENNReal.ofReal ℓ) = ENNReal.ofReal ℓ ^ n := by simp
    _ = ENNReal.ofReal (ℓ ^ n) := (ENNReal.ofReal_pow (le_of_lt Fact.out) n).symm

theorem quotient_chartRep {n : ℕ} (ℓ : ℝ) [Fact (0 < ℓ)] (z : FlatTorus n ℓ) :
    quotient ℓ (chartRep ℓ z) = z := by
  funext i
  exact AddCircle.coe_equivIoc

end PParabolic.FunctionSpaces.Internal.Periodic
