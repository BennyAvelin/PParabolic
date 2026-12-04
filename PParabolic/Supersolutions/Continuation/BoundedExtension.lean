/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Continuation.GoodSlices

import PParabolic.Regularity.Continuity.Argument.CompactExhaustion
import PParabolic.Regularity.Degenerate.ForcedFlux.NormMoment
import PParabolic.Supersolutions.Continuation.EnergyLimit
import PParabolic.Supersolutions.Continuation.HomogeneousRay
import PParabolic.Supersolutions.Continuation.OrderedLimit
import PParabolic.Supersolutions.Continuation.PastedEnergy
import PParabolic.Supersolutions.Continuation.SignedDifference
import PParabolic.Supersolutions.Continuation.TraceComparison
import PParabolic.Supersolutions.Continuation.ZeroTraceLimit

/-! # Bounded supersolution continuation

Continue a bounded finite-cylinder supersolution to the half-ray with global
energy and zero-trace estimates. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PParabolic.Supersolutions.Internal.Continuation

private structure ContinuationRayData {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (τ M : ℝ) (hM : 0 ≤ M)
    (g : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g x ∧ g x ≤ M) where
  ray : HomogeneousSeamRay hn p hp D τ M hM g hg
  wvMem : MemLp ray.wv p.q (volume.restrict (Ioi τ))
  wvValue : ∀ᵐ t ∂volume.restrict (Ioi τ),
    ((ray.wv t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        fun x => ray.v (x,t)
  Venergy : ∀ t : Set.Ici τ, ‖ray.V t‖ ^ 2 / 2 ≤ ‖g‖ ^ 2 / 2
  VpathValue : ∀ S (hτS : τ < S)
      (t : PParabolic.FunctionSpaces.Evolution.Time τ S),
    ray.V ⟨t.val, le_of_lt t.property.1⟩ =
      PParabolic.Equation.Evolution.homogeneousPath hn p hp D τ g S hτS
        (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
  Kmem : MemLp ray.K p.q (volume.restrict (D.carrier ×ˢ Ioi τ))
  Ktail : (∫⁻ z, ‖ray.K z‖ₑ ^ p.val
    ∂volume.restrict (D.carrier ×ˢ Ioi τ)) ≤ ENNReal.ofReal (‖g‖ ^ 2 / 2)

/-- A bounded
nonnegative finite-energy supersolution with zero lateral trace has one
continuation with controlled full energy, preserving the source cylinder,
trace, gradient and a monotone actual-slice construction. -/
theorem exists_bounded_supersolution_continuation {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : PParabolic.IsWienerExponent n p) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ), b < T →
      ∀ (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p (D.carrier ×ˢ Ioo b T) u G →
        ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo b T),
          0 ≤ u y ∧ u y ≤ M) →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn
          p D.carrier b T u G →
        (∃ w : ℝ → PParabolic.SobolevZero p D.geometry.1,
          MemLp w p.q (volume.restrict (Ioo b T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo b T),
            ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
              volume.restrict D.carrier] fun x => u (x, t)) →
        ∃ (U : PParabolic.Space n × ℝ → ℝ)
          (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          (∀ y ∈ D.carrier ×ˢ Ioo b T, U y = u y) ∧
          PParabolic.IsWeakSupersolutionWith p (D.carrier ×ˢ Ioi b) U H ∧
          (∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo b T), H y = G y) ∧
          (∃ w : ℝ → PParabolic.SobolevZero p D.geometry.1,
            MemLp w p.q (volume.restrict (Ioi b)) ∧
            ∀ᵐ t ∂volume.restrict (Ioi b),
              ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
                volume.restrict D.carrier] fun x => U (x, t)) ∧
          (∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b),
            0 ≤ U y ∧ U y ≤ M) ∧
          MemLp H p.q (volume.restrict (D.carrier ×ˢ Ioi b)) ∧
          essSup (sliceEnergy D U) (volume.restrict (Ioi b)) ≤
            essSup (sliceEnergy D u)
              (volume.restrict (Ioo b T)) ∧
          (∫⁻ y, ENNReal.ofReal (‖H y‖ ^ p.val)
            ∂volume.restrict (D.carrier ×ˢ Ioi b)) ≤
            (∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val)
              ∂volume.restrict (D.carrier ×ˢ Ioo b T)) +
              essSup (sliceEnergy D u)
                (volume.restrict (Ioo b T)) ∧
          (essSup (sliceEnergy D U)
              (volume.restrict (Ioi b)) +
            ∫⁻ y, ENNReal.ofReal (‖H y‖ ^ p.val)
              ∂volume.restrict (D.carrier ×ˢ Ioi b)) ≤
            ENNReal.ofReal c *
              (essSup (sliceEnergy D u)
                  (volume.restrict (Ioo b T)) +
                ∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val)
                  ∂volume.restrict (D.carrier ×ˢ Ioo b T)) ∧
          ∃ (τ : ℕ → ℝ)
            (g : ℕ → PParabolic.FunctionSpaces.ValueLp D.carrier)
            (v : ℕ → PParabolic.Space n × ℝ → ℝ)
            (Kseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
            StrictMono τ ∧ Tendsto τ atTop (𝓝 T) ∧
            (∀ j, τ j ∈ Ioo b T ∧
              (g j : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D.carrier]
                (fun x => u (x, τ j))) ∧
            (∀ j, ∀ᵐ x ∂volume.restrict D.carrier,
              0 ≤ g j x ∧ g j x ≤ M) ∧
            (∀ j, Tendsto (fun δ : ℝ => δ⁻¹ *
              ∫ t in Ioo (τ j - δ) (τ j + δ),
                (∫ x, (u (x, t) - u (x, τ j)) ^ 2
                  ∂volume.restrict D.carrier)
                ∂volume.restrict (Ioo b T)) (𝓝[>] 0) (𝓝 0)) ∧
            (∀ j S (hτS : τ j < S),
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn
                p D.carrier (τ j) S (v j) (Kseq j) ∧
              (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (τ j) S,
                (fun x => v j (x, t.val)) =ᵐ[volume.restrict D.carrier]
                  PParabolic.Equation.Evolution.homogeneousPath
                    _hn p _hp D (τ j) (g j) S hτS
                    (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))) ∧
            (let Uj : ℕ → PParabolic.Space n × ℝ → ℝ :=
               fun j y => if y.2 < τ j then u y else v j y
             let Hj : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
               fun j y => if y.2 < τ j then G y else Kseq j y
             (∀ j, PParabolic.IsWeakSupersolutionWith p
                (D.carrier ×ˢ Ioi b) (Uj j) (Hj j)) ∧
             (∀ j, ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b),
                0 ≤ Uj j y ∧ Uj j y ≤ M) ∧
             (∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b),
                Monotone (fun j => Uj j y) ∧
                  Tendsto (fun j => Uj j y) atTop (𝓝 (U y))) ∧
             ∀ C : Set (PParabolic.Space n × ℝ), IsCompact C →
               C ⊆ D.carrier ×ˢ Ioi b →
               Tendsto (fun j => eLpNorm (fun y => Hj j y - H y) 1
                 (volume.restrict C)) atTop (𝓝 0) ∧
               TendstoInMeasure (volume.restrict C) Hj atTop H) := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro D b T hbt u G hweak M hM hbound henergy hwdata
  obtain ⟨w, hw, hwvalue⟩ := hwdata
  let A : ℝ≥0∞ := essSupSliceEnergy D u b T
  let B : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (‖G y‖ ^ p.val)
    ∂volume.restrict (D.carrier ×ˢ Ioo b T)
  have hAfinite : A < ⊤ := by
    have htime := ae_timeSlices_mem_Icc_of_ae D b T M u hbound
    have hpoint : ∀ᵐ t ∂volume.restrict (Ioo b T),
        sliceEnergy D u t ≤
          ENNReal.ofReal (M ^ 2) * (volume.restrict D.carrier) Set.univ := by
      filter_upwards [htime] with t ht
      have hsq : ∀ᵐ x ∂volume.restrict D.carrier,
          ENNReal.ofReal (u (x, t) ^ 2) ≤ ENNReal.ofReal (M ^ 2) := by
        filter_upwards [ht] with x hx
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hx.1, hx.2])
      have hlin := lintegral_mono_ae hsq
      rw [sliceEnergy]
      calc
        (1 / 2 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (u (x, t) ^ 2)
            ∂volume.restrict D.carrier ≤
          (1 / 2 : ℝ≥0∞) *
            ∫⁻ x, ENNReal.ofReal (M ^ 2) ∂volume.restrict D.carrier :=
              mul_le_mul_of_nonneg_left hlin (by norm_num)
        _ = (1 / 2 : ℝ≥0∞) *
            (ENNReal.ofReal (M ^ 2) * (volume.restrict D.carrier) Set.univ) := by
              rw [lintegral_const]
        _ ≤ ENNReal.ofReal (M ^ 2) * (volume.restrict D.carrier) Set.univ := by
          have hnonneg : 0 ≤ ENNReal.ofReal (M ^ 2) *
              (volume.restrict D.carrier) Set.univ := zero_le
          exact (mul_le_mul_of_nonneg_right (by norm_num :
            (1 / 2 : ℝ≥0∞) ≤ 1) hnonneg).trans_eq (by simp)
    have hmeasure : (volume.restrict D.carrier) Set.univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact D.geometry.2.2.1.measure_lt_top
    have hCfinite : ENNReal.ofReal (M ^ 2) *
        (volume.restrict D.carrier) Set.univ < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmeasure
    have hAle : A ≤ ENNReal.ofReal (M ^ 2) *
        (volume.restrict D.carrier) Set.univ := by
      exact essSup_le_of_ae_le _ hpoint
    exact lt_of_le_of_lt hAle hCfinite
  have hBfinite : B < ⊤ := by
    have hOldMeasure :
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
          volume.restrict (D.carrier ×ˢ Ioo b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hGmem : MemLp G p.q
        (volume.restrict (D.carrier ×ˢ Ioo b T)) := hOldMeasure ▸ henergy.gradient_memLp
    have hNorm : eLpNorm G p.q
        (volume.restrict (D.carrier ×ˢ Ioo b T)) < ⊤ := hGmem.eLpNorm_lt_top
    have hMoment := PParabolic.Regularity.Internal.Necessity.eLpNorm_rpow_source_exponent
      (volume.restrict (D.carrier ×ˢ Ioo b T)) p G
    have hEq : B = (eLpNorm G p.q
        (volume.restrict (D.carrier ×ˢ Ioo b T))) ^ p.val := by
      dsimp [B]
      calc
        _ = ∫⁻ y, ‖G y‖ₑ ^ p.val
            ∂volume.restrict (D.carrier ×ˢ Ioo b T) := by
              congr 1
              ext y
              rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le,
                ofReal_norm]
        _ = _ := hMoment.symm
    rw [hEq]
    exact ENNReal.rpow_lt_top_of_nonneg p.pos.le hNorm.ne
  obtain ⟨τ, hτmono, hτlim, g, hgood, hLeb, hMSright, hMSsymm, _hsol⟩ :=
    continue_good_slices _hn p _hp D b T M hbt u G hweak hM hbound
      henergy w hw hwvalue
  have hgbound (j : ℕ) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
      0 ≤ g j x ∧ g j x ≤ M := (hgood j).2.2.2.1
  have hRayNonempty (j : ℕ) : Nonempty
      (ContinuationRayData _hn p _hp D (τ j) M hM (g j) (hgbound j)) := by
    obtain ⟨V, hVτ, hVcont, hVsemigroup, hVenergy, v, K, hvmeas, hlocal,
      hcoherent, wv, hwv, hwvValue, hwvGradient, hfinite, hvbound, hKmem,
      hKtail⟩ := exists_bounded_homogeneous_ray _hn p _hp D (τ j) M hM
        (g j) (hgbound j)
    obtain ⟨Vpath, hVpathτ, hVpathcont, hVpathsemigroup, hpathFacts⟩ :=
      exists_homogeneous_ray_path _hn p _hp D (τ j) (g j)
    have hVeq : Vpath = V := by
      funext t
      exact (hVpathsemigroup t).trans (hVsemigroup t).symm
    have hVenergyPath : ∀ t : Set.Ici (τ j),
        ‖Vpath t‖ ^ 2 / 2 ≤ ‖g j‖ ^ 2 / 2 := by
      intro t
      calc
        ‖Vpath t‖ ^ 2 / 2 = ‖V t‖ ^ 2 / 2 := by rw [hVeq]
        _ ≤ ‖g j‖ ^ 2 / 2 := hVenergy t
    have hVpathRaw (S : ℝ) (hτS : τ j < S)
        (t : PParabolic.FunctionSpaces.Evolution.Time (τ j) S) :
        Vpath ⟨t.val, le_of_lt t.property.1⟩ =
          PParabolic.Equation.Evolution.homogeneousPath _hn p _hp D (τ j) (g j) S hτS
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
      obtain ⟨z, d, U, G₀, _hwitness, _hrep, _henergy, hpath⟩ :=
        hpathFacts S hτS
      exact hpath t
    refine ⟨⟨⟨Vpath, hVpathτ, hVpathcont, v, K, wv, hwvGradient, hfinite,
      hvbound, ?_⟩, hwv, hwvValue, hVenergyPath, hVpathRaw, hKmem, hKtail⟩⟩
    · intro S hτS t
      obtain ⟨z, d, U, G₀, _hwitness, _hrep, _henergy, hpath⟩ :=
        hpathFacts S hτS
      exact hpath t
  let hray (j : ℕ) := Classical.choice (hRayNonempty j)
  let ray : (j : ℕ) → HomogeneousSeamRay _hn p _hp D (τ j) M hM (g j)
      (hgbound j) := fun j => (hray j).ray
  obtain ⟨C_D, hC_D, hpastedCore⟩ :=
    continue_pasted_energy _hn p _hp D
  have hPasted (j : ℕ) :
      ∃ wτ : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1,
        MemLp wτ p.q (volume.restrict (Ioi b)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi b),
          ((wτ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
              fun x => if t < τ j then u (x,t) else (ray j).v (x,t)) ∧
        (∀ᵐ t ∂volume.restrict (Ioi b),
          ((wτ t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
              fun x => if t < τ j then G (x,t) else (ray j).K (x,t)) ∧
        PParabolic.IsWeakSupersolutionWith p (D.carrier ×ˢ Ioi b)
          (fun y => if y.2 < τ j then u y else (ray j).v y)
          (fun y => if y.2 < τ j then G y else (ray j).K y) ∧
        (∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b),
          0 ≤ (if y.2 < τ j then u y else (ray j).v y) ∧
            (if y.2 < τ j then u y else (ray j).v y) ≤ M) ∧
        MemLp (fun y => if y.2 < τ j then G y else (ray j).K y) p.q
          (volume.restrict (D.carrier ×ˢ Ioi b)) ∧
        essSup (sliceEnergy D
          (fun y => if y.2 < τ j then u y else (ray j).v y))
          (volume.restrict (Ioi b)) ≤ A ∧
        (∫⁻ y, ENNReal.ofReal
          (‖(if y.2 < τ j then G y else (ray j).K y)‖ ^ p.val)
          ∂volume.restrict (D.carrier ×ˢ Ioi b)) ≤ B + A ∧
        ∀ S, b < S →
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b S
            (fun y => if y.2 < τ j then u y else (ray j).v y)
            (fun y => if y.2 < τ j then G y else (ray j).K y) ∧
          eLpNorm wτ p.q (volume.restrict (Ioo b S)) ≤
            ENNReal.ofReal C_D * (B + A) ^ (1 / p.val) := by
    have hτ := hgood j
    obtain ⟨wτ, _hwτeq, hwτmem, hwτvalue, hwτgradient, hpasteweak,
      hpastebound, hHmem, hAsup, hBbudget, hfinite⟩ :=
      hpastedCore hbt hτ.1.1 hτ.1.2 u G hweak hM hbound henergy
        w hw hwvalue (g j) hτ.2.1 (hgbound j) (hMSright j)
        hτ.2.2.2.2.2 (ray j) (hray j).wvMem (hray j).wvValue
        (hray j).Venergy (hray j).Kmem (hray j).Ktail
    exact ⟨wτ, hwτmem, hwτvalue, hwτgradient, hpasteweak, hpastebound,
      hHmem, hAsup, hBbudget, hfinite⟩
  let wj : ℕ → ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 :=
    fun j => Classical.choose (hPasted j)
  have hPastedSpec (j : ℕ) := Classical.choose_spec (hPasted j)
  have hwjMem (j : ℕ) : MemLp (wj j) p.q (volume.restrict (Ioi b)) :=
    (hPastedSpec j).1
  have hwjValue (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((wj j t).val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          fun x => if t < τ j then u (x,t) else (ray j).v (x,t) :=
    (hPastedSpec j).2.1
  have hpasteWeak (j : ℕ) : PParabolic.IsWeakSupersolutionWith p
      (D.carrier ×ˢ Ioi b)
      (fun y => if y.2 < τ j then u y else (ray j).v y)
      (fun y => if y.2 < τ j then G y else (ray j).K y) :=
    (hPastedSpec j).2.2.2.1
  have hpasteBound (j : ℕ) : ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b),
      0 ≤ (if y.2 < τ j then u y else (ray j).v y) ∧
        (if y.2 < τ j then u y else (ray j).v y) ≤ M :=
    (hPastedSpec j).2.2.2.2.1
  have hpasteSliceBudget (j : ℕ) :
      essSup (sliceEnergy D
        (fun y => if y.2 < τ j then u y else (ray j).v y))
        (volume.restrict (Ioi b)) ≤ A :=
    (hPastedSpec j).2.2.2.2.2.2.1
  have hpasteGradBudget (j : ℕ) :
      (∫⁻ y, ENNReal.ofReal
        (‖(if y.2 < τ j then G y else (ray j).K y)‖ ^ p.val)
        ∂volume.restrict (D.carrier ×ˢ Ioi b)) ≤ B + A :=
    (hPastedSpec j).2.2.2.2.2.2.2.1
  have hpasteHorizon (j : ℕ) (S : ℝ) (hbS : b < S) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b S
        (fun y => if y.2 < τ j then u y else (ray j).v y)
        (fun y => if y.2 < τ j then G y else (ray j).K y) ∧
      eLpNorm (wj j) p.q
        (volume.restrict (Ioo b S)) ≤ ENNReal.ofReal C_D * (B + A) ^ (1 / p.val) :=
    (hPastedSpec j).2.2.2.2.2.2.2.2 S hbS
  let Uj : ℕ → PParabolic.Space n × ℝ → ℝ :=
    fun j y => if y.2 < τ j then u y else (ray j).v y
  let Hj : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    fun j y => if y.2 < τ j then G y else (ray j).K y
  have hcomparison : ∀ i : ℕ,
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (τ i) T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          (PParabolic.Equation.Evolution.homogeneousPath _hn p _hp D (τ i) (g i) T (hgood i).1.2
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x ≤ u (x,t.val)) ∧
      ∀ σ (hτiσ : τ i < σ) (_hσT : σ < T)
        (_hactual : ((w σ).val.fst : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => u (x,σ))
        (_havg : Tendsto
          (fun δ : ℝ => PParabolic.Analysis.Internal.movingTimeAverage δ
            (Set.indicator (Ioo b T) w) σ)
          (𝓝[>] 0) (𝓝 ((Set.indicator (Ioo b T) w) σ))),
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          (ray i).V ⟨σ, le_of_lt hτiσ⟩ x ≤ u (x,σ) := by
    intro i
    let r := ray i
    have hτi := hgood i
    have hcap := continue_cap_distribution _hn p _hp D hτi.1.1 hτi.1.2
      hM u G hweak hbound henergy w hw hwvalue r.v r.K r.wv
      (hray i).wvMem (hray i).wvValue r.gradient_profile
      (r.finite_horizons T hτi.1.2).1
      (r.finite_horizons T hτi.1.2).2.2
    have hVpathCmp : ∀ t : PParabolic.FunctionSpaces.Evolution.Time (τ i) T,
        r.V ⟨t.val, le_of_lt t.property.1⟩ =
          PParabolic.Equation.Evolution.homogeneousPath _hn p _hp D (τ i) (g i) T hτi.1.2
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) := by
      simpa [r, ray] using (hray i).VpathValue T hτi.1.2
    have hcmp := homogeneous_ray_le_supersolution_on_good_slice _hn p _hp D
      hτi.1.1 hτi.1.2 hM u G hbound w hw hwvalue (g i) (hgbound i)
      (hτi.2.2.1) (hτi.2.1) (hMSright i) r.V r.initial r.continuous
      r.v r.K (r.finite_horizons T hτi.1.2).2.1
      hVpathCmp hcap
    refine ⟨hcmp.1, ?_⟩
    intro σ hτiσ hσT hactual havg
    have hσmem : σ ∈ Ioo b T := ⟨lt_trans hτi.1.1 hτiσ, hσT⟩
    have havgW : Tendsto
        (fun δ : ℝ => PParabolic.Analysis.Internal.movingTimeAverage δ
          (Set.indicator (Ioo b T) w) σ)
        (𝓝[>] 0) (𝓝 (w σ)) := by
      simpa only [Set.indicator_of_mem hσmem] using havg
    simpa [r] using hcmp.2 σ hτiσ hσT hactual havgW
  have hOrdered := continue_ordered_limit _ p _hp D hbt hM u G
    hweak hbound w τ g hτmono hτlim (fun j => ⟨(hgood j).1, (hgood j).2.1,
      (hgood j).2.2.1, hLeb j⟩) hgbound ray hcomparison
    hpasteWeak hpasteBound
  rcases hOrdered with ⟨_horder, U, hUold, hUmeas, hUbound,
    hUmonolim, hUlp⟩
  have hABfinite : B + A < ⊤ := ENNReal.add_lt_top.mpr ⟨hBfinite, hAfinite⟩
  let Cprof : ℝ≥0∞ := ENNReal.ofReal C_D * (B + A) ^ (1 / p.val)
  have hCprof : Cprof < ⊤ := by
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) p.pos.le) hABfinite.ne
  have hUjLimit : ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioi b),
      Tendsto (fun j => Uj j y) atTop (𝓝 (U y)) := hUmonolim.mono fun _ h => h.2
  have hZeroTrace := exists_zeroTrace_profile_of_ordered_limit p D hM Uj U hUmeas
    hpasteBound hUjLimit wj hwjMem hwjValue Cprof hCprof
    (fun j S hbS => (hpasteHorizon j S hbS).2)
  rcases hZeroTrace with ⟨wU, hwUmem, hwUvalue⟩
  have hLimit := exists_energy_gradient_of_ordered_limit _hn p _hp D hM A (B + A)
    hAfinite hABfinite U Uj Hj hUmeas hpasteWeak hpasteBound hUjLimit
    hpasteSliceBudget hpasteGradBudget
  rcases hLimit with ⟨H, hHweak, hHmem, hUenergy, hHenergy, hGradConv⟩
  have hOldOpen : IsOpen (D.carrier ×ˢ Ioo b T) := D.geometry.1.prod isOpen_Ioo
  have hOldMeas : MeasurableSet (D.carrier ×ˢ Ioo b T) := hOldOpen.measurableSet
  have hInfOpen : IsOpen (D.carrier ×ˢ Ioi b) := D.geometry.1.prod isOpen_Ioi
  have hInfMeas : MeasurableSet (D.carrier ×ˢ Ioi b) := hInfOpen.measurableSet
  have hOldSubset : D.carrier ×ˢ Ioo b T ⊆ D.carrier ×ˢ Ioi b := by
    rintro ⟨x, t⟩ ⟨hxD, hbt', htT⟩
    exact ⟨hxD, hbt'⟩
  obtain ⟨Kcompact, hKcompact, hKold, hKmono, hKcofinal⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.exists_compact_exhaustion
      (D.carrier ×ˢ Ioo b T) hOldOpen
  have hKcover : ∀ y ∈ D.carrier ×ˢ Ioo b T, ∃ j, y ∈ Kcompact j := by
    intro y hy
    have hsingle : ({y} : Set (PParabolic.Space n × ℝ)) ⊆
        D.carrier ×ˢ Ioo b T := by
      intro z hz
      simpa only [Set.mem_singleton_iff.mp hz] using hy
    obtain ⟨j, hj⟩ := hKcofinal {y} isCompact_singleton hsingle
    exact ⟨j, interior_subset (hj (by simp))⟩
  have hOldMeasure :
      PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b T =
        volume.restrict (D.carrier ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hGmem : MemLp G p.q (volume.restrict (D.carrier ×ˢ Ioo b T)) :=
    hOldMeasure ▸ henergy.gradient_memLp
  have hHEqOn : ∀ j, ∀ᵐ y ∂volume.restrict (Kcompact j), H y = G y := by
    intro j
    let K := Kcompact j
    by_cases hKne : K.Nonempty
    · obtain ⟨zmax, hzmax, hmax⟩ := (hKcompact j).exists_isMaxOn hKne
        continuous_snd.continuousOn
      have htop : zmax.2 < T := (hKold j hzmax).2.2
      have hEventually : ∀ᶠ k : ℕ in atTop, zmax.2 < τ k :=
        hτlim.eventually (Ioi_mem_nhds htop)
      have hKsubsetInf : K ⊆ D.carrier ×ˢ Ioi b := hKold j |>.trans hOldSubset
      have hConvK := hGradConv K (hKcompact j) hKsubsetInf
      have hEqNorm : ∀ᶠ k : ℕ in atTop,
          eLpNorm (fun y => Hj k y - H y) 1 (volume.restrict K) =
            eLpNorm (fun y => G y - H y) 1 (volume.restrict K) := by
        filter_upwards [hEventually] with k hk
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem (hKcompact j).measurableSet] with y hy
        have hyt : y.2 ≤ zmax.2 := by
          simpa only [Set.mem_ofPred_eq] using hmax hy
        simp [Hj, lt_of_le_of_lt hyt hk]
      have hConst : Tendsto
          (fun _ : ℕ => eLpNorm (fun y => G y - H y) 1 (volume.restrict K))
          atTop (𝓝 0) :=
        hConvK.1.congr' hEqNorm
      have hNormZero : eLpNorm (fun y => G y - H y) 1
          (volume.restrict K) = 0 := by
        exact tendsto_nhds_unique tendsto_const_nhds hConst
      have hGonK : MemLp G p.q (volume.restrict K) :=
        hGmem.mono_measure (Measure.restrict_mono_set volume (hKold j))
      have hHonK : MemLp H p.q (volume.restrict K) :=
        hHmem.mono_measure
          (Measure.restrict_mono_set volume (hKsubsetInf))
      have hDiffMeas : AEStronglyMeasurable (fun y => G y - H y)
          (volume.restrict K) := hGonK.aestronglyMeasurable.sub hHonK.aestronglyMeasurable
      have hDiffMem : MemLp (fun y => G y - H y) 1
          (volume.restrict K) := ⟨hDiffMeas, by rw [hNormZero]; exact ENNReal.coe_lt_top⟩
      have hzero := (eLpNorm_eq_zero_iff hDiffMeas one_ne_zero).mp hNormZero
      filter_upwards [hzero] with y hy
      exact (sub_eq_zero.mp hy).symm
    · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
      simp [K, hKempty]
  have hEqOnQ : ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo b T), H y = G y := by
    have hEqOnQK (j : ℕ) : ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo b T),
        y ∈ Kcompact j → H y = G y := by
      apply (ae_restrict_iff' hOldMeas).2
      filter_upwards [(ae_restrict_iff' (hKcompact j).measurableSet).mp
        (hHEqOn j)] with y hyK
      intro _hyQ hyK'
      exact hyK hyK'
    have hCover : ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo b T),
        ∃ j, y ∈ Kcompact j := by
      filter_upwards [ae_restrict_mem hOldMeas] with y hy
      exact hKcover y hy
    have hAll : ∀ᵐ y ∂volume.restrict (D.carrier ×ˢ Ioo b T),
        ∀ j, y ∈ Kcompact j → H y = G y := ae_all_iff.mpr hEqOnQK
    filter_upwards [hCover, hAll] with y hyCover hyAll
    obtain ⟨j, hyK⟩ := hyCover
    exact hyAll j hyK
  refine ⟨U, H, hUold, hHweak, hEqOnQ, ?_, hUbound, hHmem,
    hUenergy, hHenergy, ?_, ?_⟩
  · exact ⟨wU, hwUmem, hwUvalue⟩
  · have hFull : essSup (sliceEnergy D U)
        (volume.restrict (Ioi b)) +
        (∫⁻ y, ENNReal.ofReal (‖H y‖ ^ p.val)
          ∂volume.restrict (D.carrier ×ˢ Ioi b)) ≤ 2 * (A + B) := by
      calc
        _ ≤ A + (B + A) := add_le_add hUenergy hHenergy
        _ = (A + A) + B := by ac_rfl
        _ ≤ (A + A) + (B + B) := by
          calc
            (A + A) + B = B + (A + A) := by ac_rfl
            _ ≤ (B + B) + (A + A) :=
              add_le_add_left (show B ≤ B + B from le_add_self) (A + A)
            _ = (A + A) + (B + B) := by ac_rfl
        _ = 2 * (A + B) := by rw [two_mul]; ac_rfl
    simpa [A, B, essSupSliceEnergy] using hFull
  · refine ⟨τ, g, fun j => (ray j).v, fun j => (ray j).K,
      hτmono, hτlim, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      exact ⟨(hgood j).1, by simpa using (hgood j).2.1⟩
    · exact hgbound
    · exact hMSsymm
    · intro j S hτS
      refine ⟨(ray j).finite_horizons S hτS |>.1, ?_⟩
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior] using
        (ray j).finite_horizons S hτS |>.2.1
    · refine ⟨hpasteWeak, hpasteBound, hUmonolim, ?_⟩
      intro C hC hCQ
      exact hGradConv C hC hCQ

end PParabolic.Supersolutions.Internal.Continuation
