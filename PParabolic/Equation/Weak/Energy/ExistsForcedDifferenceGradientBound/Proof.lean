/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.Necessity.ForcedDifference
public import PParabolic.Regularity.Degenerate.ForcedFlux.Decomposition
public import PParabolic.Regularity.Degenerate.ForcedFlux.DyadicFlux
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
public import PParabolic.Equation.Weak.TraceFilter

import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Equation.Weak.Trace.InitialTraceAverages
import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Regularity.Degenerate.ForcedFlux.BandOptimization
import PParabolic.Regularity.Degenerate.ForcedFlux.InitialTrace
import Mathlib.Tactic

@[expose] public section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section

namespace PParabolic.Internal.TierA

/-- In dimension at least two and for p > 2, the forced difference of the eligible energy solutions
on a bounded open domain or the whole space has the stated gradient bound. -/
theorem exists_forcedDifference_gradient_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D)
      (_hDomain : Bornology.IsBounded D ∨ D = Set.univ)
      (b c : ℝ) (_hbc : b < c)
      (u v : PParabolic.Space n × ℝ → ℝ)
      (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c u Gu →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c v Gv →
      (∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c,
        |u y| ≤ B ∧ |v y| ≤ B) →
      (∃ B : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b c),
        MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |u (x,t)|^2) + (∫ x in D, |v (x,t)|^2) ≤ B) →
      (Bornology.IsBounded D → ∀ᵐ t ∂volume.restrict (Ioo b c),
        PParabolic.MemSobolevZero p D (fun x => u (x,t)-v (x,t))
          (fun x => Gu (x,t)-Gv (x,t))) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c, 0 ≤ u y-v y) →
      ∀ (f : PParabolic.Space n × ℝ → ℝ),
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c, 0 ≤ f y) →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b c),
        (∫ y, -(u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
          inner ℝ (PParabolic.Equation.pFlux p (Gu y)-PParabolic.Equation.pFlux p (Gv y))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) =
        ∫ y, f y*φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c) →
      Tendsto (fun t : ℝ =>
        eLpNorm (fun x => u (x,t)-v (x,t)) 2 (volume.restrict D))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 (0:ℝ≥0∞)) →
      let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c
      let M := ∫⁻ y, ENNReal.ofReal (f y) ∂μ
      let lam := (n:ℝ)*(p.val-2)+p.val
      (∫⁻ y, ENNReal.ofReal (‖Gu y-Gv y‖^(p.val-1)) ∂μ) ≤
        ENNReal.ofReal (C*(c-b)^(1/lam)) * M^(1+(p.val-2)/lam) ∧
      (M ≠ ⊤ →
        Integrable f μ ∧ M.toReal = (∫ y, f y ∂μ) ∧
        Integrable (fun y => ‖Gu y-Gv y‖^(p.val-1)) μ ∧
        (∫ y, ‖Gu y-Gv y‖^(p.val-1) ∂μ) ≤
          C*(c-b)^(1/lam)*M.toReal^(1+(p.val-2)/lam)) := by
  classical
  obtain ⟨Craw, hCraw, hRawBounded, hRawWhole⟩ :=
    PParabolic.forcedDifference_gradient_bound hn p
  let A : ℝ := (2:ℝ)^(p.val-2)
  let L : ℝ := (4*A)^((p.val-1)/p.val)
  let Hsrc : ℝ := (Craw:ℝ) * A
  let H : ℝ := L * Hsrc^(1/p.val)
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hHsrc : 0 < Hsrc := by
    dsimp [Hsrc]
    exact mul_pos (by exact_mod_cast hCraw) hA
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨C, hC, hPositiveMass⟩ :=
    PParabolic.Regularity.Internal.Necessity.integral_flux_norm_le_of_dyadic_band_bounds
      hn p hp L H hL hH
  refine ⟨C, hC, ?_⟩
  intro D hD hDomain b c hbc u v Gu Gv hu hv hbound hL2 hzero hpositive f hf hf0 hequation htrace
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b c
  let M := ∫⁻ y, ENNReal.ofReal (f y) ∂μ
  let w : PParabolic.Space n × ℝ → ℝ := fun y => u y-v y
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y => Gu y-Gv y
  let lam : ℝ := (n:ℝ)*(p.val-2)+p.val
  let q : ℝ := 1+(p.val-2)/lam
  have htraceIface := PParabolic.Regularity.Internal.Necessity.initialTrace_and_zero_trace_sections_sub
    hbc u v Gu Gv hu hv htrace hzero
  have hinitial := htraceIface.1
  have hproducer :
      ∀ k : ℝ, 0 < k →
        (∫⁻ y, if 0 < w y ∧ w y < k then ENNReal.ofReal (‖g y‖^p.val) else 0 ∂μ) ≤
          ENNReal.ofReal (A*k)*M ∧
        μ {y | k < w y} ≤
          min ((ENNReal.ofReal (c-b)*M)/ENNReal.ofReal k)
            (((Craw:ENNReal)*M^(p.val/(n:ℝ))*
              (ENNReal.ofReal (A*k)*M))/ENNReal.ofReal (k^(p.val+p.val/(n:ℝ)))) := by
    rcases hDomain with hDb | hUniv
    · have hIface := htraceIface.2 hDb
      have hr := hRawBounded hD hDb hbc u v Gu Gv hu hv hL2 hIface
        hpositive f hf hf0 hequation hp hinitial
      intro k hk
      have hlev := hr.2.2 k hk
      refine ⟨?_, ?_⟩
      · simpa [μ, M, w, g, A] using hlev.2.1
      · simpa [μ, M, w, A] using hlev.2.2.2
    · subst D
      rcases hbound with ⟨B, hB⟩
      have hUb : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (Set.univ : Set (PParabolic.Space n)) b c, |u y| ≤ B :=
        ⟨B, hB.mono fun _ hy => hy.1⟩
      have hVb : ∃ B : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          (Set.univ : Set (PParabolic.Space n)) b c, |v y| ≤ B :=
        ⟨B, hB.mono fun _ hy => hy.2⟩
      have hr := hRawWhole u v Gu Gv hu hv (by simpa using hL2) hUb hVb
        hpositive f hf hf0 hequation hp hbc hinitial
      intro k hk
      have hlev := hr.2.2 k hk
      refine ⟨?_, ?_⟩
      · simpa [μ, M, w, g, A] using hlev.2.1
      · simpa [μ, M, w, A] using hlev.2.2.2
  have hw : AEStronglyMeasurable w μ := by
    dsimp [w, μ]
    exact hu.value_memLp.aestronglyMeasurable.sub hv.value_memLp.aestronglyMeasurable
  have hg : AEStronglyMeasurable g μ := by
    dsimp [g, μ]
    exact hu.gradient_memLp.aestronglyMeasurable.sub hv.gradient_memLp.aestronglyMeasurable
  have hfluxNonneg (y : PParabolic.Space n × ℝ) : 0 ≤ ‖g y‖^(p.val-1) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hlam : 0 < lam := by
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
    dsimp [lam]
    positivity
  have hqpos : 0 < q := by dsimp [q, lam]; positivity
  have hfinite : M ≠ ⊤ →
      Integrable f μ ∧ M.toReal = (∫ y, f y ∂μ) ∧
      Integrable (fun y => ‖g y‖^(p.val-1)) μ ∧
      (∫ y, ‖g y‖^(p.val-1) ∂μ) ≤
        C*(c-b)^(1/lam)*M.toReal^q := by
    intro hMtop
    have hfInt : Integrable f μ := by
      apply (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
        hf.aestronglyMeasurable hf0).mp
      simpa [M] using hMtop
    have hmassOfReal : ENNReal.ofReal (∫ y, f y ∂μ) = M := by
      rw [ofReal_integral_eq_lintegral_ofReal hfInt hf0]
    have hmassReal : M.toReal = (∫ y, f y ∂μ) := by
      have hh := congrArg ENNReal.toReal hmassOfReal
      rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hf0)] at hh
      exact hh.symm
    have hMofReal : M = ENNReal.ofReal M.toReal :=
      (ENNReal.ofReal_toReal hMtop).symm
    have hMpow (r : ℝ) (hr : 0 ≤ r) : M^r = ENNReal.ofReal (M.toReal^r) := by
      calc
        M^r = (ENNReal.ofReal M.toReal)^r := congrArg (fun x : ENNReal => x^r) hMofReal
        _ = ENNReal.ofReal (M.toReal^r) :=
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr
    have hOfRealMulM (x : ℝ) (hx : 0 ≤ x) :
        ENNReal.ofReal x*M = ENNReal.ofReal (x*M.toReal) := by
      calc
        ENNReal.ofReal x*M = ENNReal.ofReal x*ENNReal.ofReal M.toReal :=
          congrArg (fun z : ENNReal => ENNReal.ofReal x*z) hMofReal
        _ = ENNReal.ofReal (x*M.toReal) := (ENNReal.ofReal_mul hx).symm
    by_cases hMzero : M = 0
    · have hgrad := PParabolic.Regularity.Internal.Necessity.ae_gradient_eq_of_zero_forcing_mass
        hn p hp hD hDomain hbc u v Gu Gv hu hv hbound hL2 hzero hpositive
        f hf hf0 hequation htrace hMzero
      have hfluxZero : (fun y => ‖g y‖^(p.val-1)) =ᵐ[μ] (fun _ => (0:ℝ)) := by
        filter_upwards [hgrad] with y hy
        have hg0 : g y = 0 := sub_eq_zero.mpr hy
        rw [hg0, norm_zero, Real.zero_rpow (by linarith [hp] : p.val-1 ≠ 0)]
      have hfluxInt : Integrable (fun y => ‖g y‖^(p.val-1)) μ :=
        (show Integrable (fun y : PParabolic.Space n × ℝ => (0:ℝ)) μ from
          MeasureTheory.integrable_zero (PParabolic.Space n × ℝ) ℝ μ).congr hfluxZero.symm
      have hfluxRealZero : (∫ y, ‖g y‖^(p.val-1) ∂μ) = 0 := by
        calc
          _ = ∫ y, (0:ℝ) ∂μ := integral_congr_ae hfluxZero
          _ = 0 := by simp
      have hRHSzero : C*(c-b)^(1/lam)*M.toReal^q = 0 := by
        simp [hMzero, Real.zero_rpow hqpos.ne']
      have hfluxReal : (∫ y, ‖g y‖^(p.val-1) ∂μ) ≤
          C*(c-b)^(1/lam)*M.toReal^q := by
        rw [hfluxRealZero, hRHSzero]
      exact ⟨hfInt, hmassReal, hfluxInt, hfluxReal⟩
    · have hMpos : 0 < M.toReal := ENNReal.toReal_pos hMzero hMtop
      have hMnonneg : 0 ≤ M.toReal := hMpos.le
      have hDur : 0 < c-b := sub_pos.mpr hbc
      have hz : ∀ᵐ y ∂μ, w y = 0 → g y = 0 := by
        rcases hDomain with hDb | hUniv
        · simpa [w, g, μ] using
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level
              (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient
                hD hDb hu hv)
              hD hDb 0
        · subst D
          simpa [w, g, μ] using
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_sub_eq_zero_of_value_sub_eq_zero_univ
              u v Gu Gv hu hv
      have henergy : Integrable (fun y => ‖g y‖^p.val) μ := by
        have h := hu.gradient_memLp.sub hv.gradient_memLp
        simpa only [PParabolic.Exponent.q_toReal, Pi.sub_apply, g] using
          h.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      have hpn : 0 ≤ p.val/(n:ℝ) := by positivity
      have hsourcePow :
          ∀ k : ℝ, 0 < k →
            μ {y | k < w y} ≤ ENNReal.ofReal
              (Hsrc*M.toReal^(1+p.val/(n:ℝ))*k^(-(p.val-1+p.val/(n:ℝ)))) := by
        intro k hk
        have hmin := (hproducer k hk).2
        have hMpowReal : M.toReal^(p.val/(n:ℝ))*M.toReal =
            M.toReal^(1+p.val/(n:ℝ)) := by
          calc
            M.toReal^(p.val/(n:ℝ))*M.toReal =
                M.toReal^(p.val/(n:ℝ))*M.toReal^1 := by rw [Real.rpow_one]
            _ = M.toReal^(p.val/(n:ℝ)+1) := (Real.rpow_add hMpos _ _).symm
            _ = M.toReal^(1+p.val/(n:ℝ)) := by congr 1; ring
        have hkpow : k/k^(p.val+p.val/(n:ℝ)) =
            k^(-(p.val-1+p.val/(n:ℝ))) := by
          calc
            k/k^(p.val+p.val/(n:ℝ)) = k^1/k^(p.val+p.val/(n:ℝ)) := by rw [Real.rpow_one]
            _ = k^(1-(p.val+p.val/(n:ℝ))) := (Real.rpow_sub hk _ _).symm
            _ = k^(-(p.val-1+p.val/(n:ℝ))) := by congr 1; ring
        have hEq :
            (Craw:ENNReal)*M^(p.val/(n:ℝ))*(ENNReal.ofReal (A*k)*M)/
                ENNReal.ofReal (k^(p.val+p.val/(n:ℝ))) =
              ENNReal.ofReal (Hsrc*M.toReal^(1+p.val/(n:ℝ))*
                k^(-(p.val-1+p.val/(n:ℝ)))) := by
          calc
            _ = ENNReal.ofReal ((Craw:ℝ)*M.toReal^(p.val/(n:ℝ))*
                ((A*k)*M.toReal)/k^(p.val+p.val/(n:ℝ))) := by
              rw [← ENNReal.ofReal_coe_nnreal, hMpow _ hpn,
                hOfRealMulM (A*k) (mul_nonneg hA.le hk.le)]
              rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (Craw:ℝ))]
              rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (Craw:ℝ)*M.toReal^(p.val/(n:ℝ)))]
              rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hk _)]
            _ = ENNReal.ofReal (Hsrc*M.toReal^(1+p.val/(n:ℝ))*
                k^(-(p.val-1+p.val/(n:ℝ)))) := by
              congr 1
              calc
                (Craw:ℝ)*M.toReal^(p.val/(n:ℝ))*((A*k)*M.toReal)/
                    k^(p.val+p.val/(n:ℝ)) =
                  (Craw:ℝ)*A*(M.toReal^(p.val/(n:ℝ))*M.toReal)*
                    (k/k^(p.val+p.val/(n:ℝ))) := by ring
                _ = (Craw:ℝ)*A*M.toReal^(1+p.val/(n:ℝ))*
                      k^(-(p.val-1+p.val/(n:ℝ))) := by rw [hMpowReal, hkpow]
                _ = Hsrc*M.toReal^(1+p.val/(n:ℝ))*
                      k^(-(p.val-1+p.val/(n:ℝ))) := by rfl
        calc
          _ ≤ min _ _ := hmin
          _ ≤ ((Craw:ENNReal)*M^(p.val/(n:ℝ))*
              (ENNReal.ofReal (A*k)*M))/ENNReal.ofReal (k^(p.val+p.val/(n:ℝ))) := min_le_right _ _
          _ = _ := hEq
      have hcap : ∀ r : ℝ, 0 < r →
          (∫⁻ y, if 0 < w y ∧ w y < r then ENNReal.ofReal (‖g y‖^p.val) else 0 ∂μ) ≤
            ENNReal.ofReal (A*r*M.toReal) := by
        intro r hr
        have hcapRaw := (hproducer r hr).1
        calc
          _ ≤ ENNReal.ofReal (A*r)*M := hcapRaw
          _ = ENNReal.ofReal (A*r*M.toReal) := by
            exact hOfRealMulM (A*r) (mul_nonneg hA.le hr.le)
      have hlow : ∀ k : ℝ, 0 < k →
          μ {y | k < w y} ≤ ENNReal.ofReal ((c-b)*M.toReal/k) := by
        intro k hk
        have hmin := (hproducer k hk).2
        calc
          _ ≤ min _ _ := hmin
          _ ≤ (ENNReal.ofReal (c-b)*M)/ENNReal.ofReal k := min_le_left _ _
          _ = ENNReal.ofReal ((c-b)*M.toReal/k) := by
            rw [hOfRealMulM (c-b) hDur.le, ← ENNReal.ofReal_div_of_pos hk]
      have hbands : ∀ k : ℝ, 0 < k →
          Integrable (fun y => ‖g y‖^(p.val-1)) (μ.restrict {y | k < w y ∧ w y ≤ 2*k}) ∧
          (∫ y in {y | k < w y ∧ w y ≤ 2*k}, ‖g y‖^(p.val-1) ∂μ) ≤
            L*M.toReal*(c-b)^(1/p.val)*k^((p.val-2)/p.val) ∧
          (∫ y in {y | k < w y ∧ w y ≤ 2*k}, ‖g y‖^(p.val-1) ∂μ) ≤
            H*M.toReal^(1+1/(n:ℝ))*k^(-1/(n:ℝ)) := by
        intro k hk
        have hband := PParabolic.Regularity.Internal.Necessity.integral_flux_norm_on_band_le
          hn p hp μ w g hw henergy M.toReal (c-b) Hsrc hMpos hDur hHsrc
          hcap hlow hsourcePow k hk
        have hE : 0 < (2:ℝ)*A := by positivity
        have hN : 0 < (n:ℝ) := by
          exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
        have hLow := hband.2.1
        rw [show A*(4*k)*M.toReal = ((2:ℝ)*A)*(2*k)*M.toReal by ring] at hLow
        rw [PParabolic.Regularity.Internal.Necessity.forced_band_low_powers
          p.val ((2:ℝ)*A) (c-b) M.toReal k hp hE hDur hMpos hk] at hLow
        have hHigh := hband.2.2
        rw [show A*(4*k)*M.toReal = ((2:ℝ)*A)*(2*k)*M.toReal by ring] at hHigh
        rw [PParabolic.Regularity.Internal.Necessity.forced_band_high_powers
          (n:ℝ) p.val ((2:ℝ)*A) Hsrc M.toReal k hN hp hE hHsrc hMpos hk] at hHigh
        have hcoeff : (2:ℝ)*(2*A) = 4*A := by ring
        exact ⟨hband.1, by simpa [L, hcoeff] using hLow,
          by simpa [L, H, hcoeff] using hHigh⟩
      obtain ⟨_, hfluxInt, hfluxReal⟩ :=
        hPositiveMass μ w hw hpositive g hg hz M.toReal (c-b) hMpos hDur hbands
      exact ⟨hfInt, hmassReal, hfluxInt, by simpa [q, lam] using hfluxReal⟩
  have hfluxBound :
      (∫⁻ y, ENNReal.ofReal (‖g y‖^(p.val-1)) ∂μ) ≤
        ENNReal.ofReal (C*(c-b)^(1/lam))*M^q := by
    by_cases hMtop : M = ⊤
    · have hcoef : ENNReal.ofReal (C*(c-b)^(1/lam)) ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr
          (mul_pos hC (Real.rpow_pos_of_pos (sub_pos.mpr hbc) _))
      have hright : ENNReal.ofReal (C*(c-b)^(1/lam))*M^q = ⊤ := by
        rw [hMtop, ENNReal.top_rpow_of_pos hqpos]
        exact ENNReal.mul_top hcoef
      exact le_of_le_of_eq le_top hright.symm
    · have hfin := hfinite hMtop
      have hMofReal : M = ENNReal.ofReal M.toReal :=
        (ENNReal.ofReal_toReal hMtop).symm
      have hMpow : M^q = ENNReal.ofReal (M.toReal^q) := by
        calc
          M^q = (ENNReal.ofReal M.toReal)^q := congrArg (fun x : ENNReal => x^q) hMofReal
          _ = ENNReal.ofReal (M.toReal^q) :=
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (le_of_lt hqpos)
      have hfactor : ENNReal.ofReal (C*(c-b)^(1/lam)*M.toReal^q) =
          ENNReal.ofReal (C*(c-b)^(1/lam))*M^q := by
        calc
          ENNReal.ofReal (C*(c-b)^(1/lam)*M.toReal^q) =
              ENNReal.ofReal (C*(c-b)^(1/lam))*ENNReal.ofReal (M.toReal^q) :=
            ENNReal.ofReal_mul (by positivity : 0 ≤ C*(c-b)^(1/lam))
          _ = ENNReal.ofReal (C*(c-b)^(1/lam))*M^q := by rw [hMpow]
      have hlin := ofReal_integral_eq_lintegral_ofReal hfin.2.2.1
        (ae_of_all _ fun y => hfluxNonneg y)
      calc
        _ = ENNReal.ofReal (∫ y, ‖g y‖^(p.val-1) ∂μ) := hlin.symm
        _ ≤ ENNReal.ofReal (C*(c-b)^(1/lam)*M.toReal^q) :=
          ENNReal.ofReal_le_ofReal hfin.2.2.2
        _ = _ := hfactor
  change
    ((∫⁻ y, ENNReal.ofReal (‖g y‖^(p.val-1)) ∂μ) ≤
        ENNReal.ofReal (C*(c-b)^(1/lam))*M^q) ∧
      (M ≠ ⊤ →
        Integrable f μ ∧ M.toReal = (∫ y, f y ∂μ) ∧
        Integrable (fun y => ‖g y‖^(p.val-1)) μ ∧
        (∫ y, ‖g y‖^(p.val-1) ∂μ) ≤ C*(c-b)^(1/lam)*M.toReal^q)
  exact ⟨hfluxBound, hfinite⟩

end PParabolic.Internal.TierA
