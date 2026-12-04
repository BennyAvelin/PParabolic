/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.PositiveLevelEndpointShell
public import PParabolic.Equation.Weak.RawOpen
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology
open Wiener.LocalEnergy.Degenerate

namespace Wiener.Resolutivity.Regularity

/-- The arithmetic, endpoint energy, trace, and measure bounds for the
intrinsic-time estimate on the original open-cylinder data. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr5_source_paragraph_composition (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ 4*A*(5*(n:ℝ))^p.val ≤ C ∧
    ∀ (r k gamma s : ℝ) (y : PParabolic.Space n),
      0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n), IsOpen U →
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ
        Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C)) ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
      ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ k < u (x,s)} →
      ∀ tau : ℝ, tau ∈ Ioo s
          (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) →
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
        let eps : ℝ := gamma/(5*(n:ℝ))
        (0 < eps ∧ 0 < eps*r ∧ 0 < (eps*r)^p.val ∧
          0 < tau-s ∧ 0 < k^p.val ∧ 0 < gamma*k^2 ∧
          0 < k^2 ∧ 0 < (5*(n:ℝ))^p.val ∧ 0 < C⁻¹ ∧
          0 < (eps*r)^(-p.val) ∧
          A*k^p.val*(tau-s)*(eps*r)^(-p.val) ≤
            A*(5*(n:ℝ))^p.val*C⁻¹*gamma*k^2 ∧
          A*(5*(n:ℝ))^p.val*C⁻¹*gamma*k^2 ≤ gamma/4*k^2) ∧
        ((∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r,
            (max (k-u (x,tau)) 0)^2) ≤
            (1-3*gamma/4)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal +
              A*k^p.val*(tau-s)*(eps*r)^(-p.val)*
                (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal ∧
          (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r,
            (max (k-u (x,tau)) 0)^2) ≤
            (1-gamma/2)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal) ∧
        ((MemLp (fun x => u (x,tau)) 2
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2))) ∧
          AEStronglyMeasurable (fun x => u (x,tau))
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)) ∧
          (∀ᵐ x ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r), 0 ≤ u (x,tau)) ∧
          volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) < ⊤ ∧
          IsFiniteMeasure (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)) ∧
          (∫ x, (max (k-u (x,tau)) 0)^2
              ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)) ≤
            (1-gamma/2)*k^2*
              ((volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)) Set.univ).toReal) ∧
        ENNReal.ofReal (gamma/8)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
          volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ gamma*k/8 < u (x,tau)}) := by
  have hn0 : 0 < n := by omega
  obtain ⟨A, hA, hendpoint⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_endpoint_shell hn0 p
  let C : ℝ := 4*A*(5*(n:ℝ))^p.val
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hCbound : 4*A*(5*(n:ℝ))^p.val ≤ C := le_of_eq rfl
  refine ⟨A, C, hA, hC, hCbound, ?_⟩
  intro r k gamma s y hr hk hg hg1 U u G hU hcover hweak hnon hs hdonor
    tau htau hgood
  let eps : ℝ := gamma/(5*(n:ℝ))
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hn5 : 0 < 5*(n:ℝ) := by positivity
  have heps : 0 < eps := by
    dsimp [eps]
    exact div_pos hg hn5
  have hepsr : 0 < eps*r := mul_pos heps hr
  have hepsrp : 0 < (eps*r)^p.val := Real.rpow_pos_of_pos hepsr p.val
  have hτs : 0 < tau-s := sub_pos.mpr htau.1
  have hkpow : 0 < k^p.val := Real.rpow_pos_of_pos hk p.val
  have hk2 : 0 < k^2 := pow_pos hk 2
  have hgamk : 0 < gamma*k^2 := mul_pos hg (sq_pos_of_pos hk)
  have h5pow : 0 < (5*(n:ℝ))^p.val := Real.rpow_pos_of_pos hn5 p.val
  have hCinv : 0 < C⁻¹ := inv_pos.mpr hC
  have hinvpow : 0 < (eps*r)^(-p.val) := Real.rpow_pos_of_pos hepsr (-p.val)
  have hCfactor : A*(5*(n:ℝ))^p.val*C⁻¹ = (1:ℝ)/4 := by
    dsimp [C]
    field_simp [ne_of_gt hA, ne_of_gt h5pow]
  have htime : tau-s ≤
      k^(2-p.val)*gamma^(p.val+1)*r^p.val/(4*A*(5*(n:ℝ))^p.val) := by
    have hlt : tau <
        s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/(4*A*(5*(n:ℝ))^p.val) := by
      simpa [C] using htau.2
    linarith
  have herror := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_intrinsic_error
    hn0 p.val A r k gamma (tau-s) hA hr hk hg htime
  have herrorDisplay :
      A*k^p.val*(tau-s)*(eps*r)^(-p.val) ≤
        A*(5*(n:ℝ))^p.val*C⁻¹*gamma*k^2 := by
    have hpow : (eps*r)^(-p.val) = ((eps*r)^p.val)⁻¹ := by
      rw [Real.rpow_neg hepsr.le]
    calc
      A*k^p.val*(tau-s)*(eps*r)^(-p.val) =
          A*k^p.val*(tau-s)/((eps*r)^p.val) := by rw [hpow]; ring
      _ ≤ gamma/4*k^2 := herror
      _ = A*(5*(n:ℝ))^p.val*C⁻¹*gamma*k^2 := by rw [hCfactor]; ring_nf
  have herrorQuarter :
      A*(5*(n:ℝ))^p.val*C⁻¹*gamma*k^2 ≤ gamma/4*k^2 := by
    rw [hCfactor]
    ring_nf
    exact le_rfl
  have hcoverTop :
      PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ
        Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) ⊆ U := hcover
  have htop : s < s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C := by
    apply lt_add_of_pos_right
    apply div_pos
    · exact mul_pos (mul_pos
        (Real.rpow_pos_of_pos hk (2-p.val))
        (Real.rpow_pos_of_pos hg (p.val+1)))
        (Real.rpow_pos_of_pos hr p.val)
    · exact hC
  have hend := hendpoint r k gamma s
      (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) y hr hk hg hg1
      U u G hU hcoverTop hweak hnon hs hdonor tau htau hgood
  have hendDisplay :
      (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
        (1-3*gamma/4)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal +
          A*k^p.val*(tau-s)*(eps*r)^(-p.val)*
            (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
    have hpow : (eps*r)^(-p.val) = ((eps*r)^p.val)⁻¹ := by
      rw [Real.rpow_neg hepsr.le]
    calc
      _ ≤ (1-3*gamma/4)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal +
            A*k^p.val*(tau-s)/((eps*r)^p.val)*
              (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
        simpa only [eps] using hend
      _ = _ := by rw [hpow]; ring
  have hquad :
      (∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall y r, (max (k-u (x,tau)) 0)^2) ≤
        (1-gamma/2)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by
    calc
      _ ≤ (1-3*gamma/4)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal +
            A*k^p.val*(tau-s)*(eps*r)^(-p.val)*
              (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := hendDisplay
      _ ≤ (1-3*gamma/4)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal +
            (gamma/4*k^2)*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_right
            (herrorDisplay.trans herrorQuarter) (ENNReal.toReal_nonneg))
      _ = (1-gamma/2)*k^2*(volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)).toReal := by ring
  have hgoodLimit : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,tau-a)-u (x,tau)) 2
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_one_mul, sub_eq_add_neg] using hgood.2
  have hterminal := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_terminal_slice
    r s tau (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) y hr htau.1 htau.2
    U u hcoverTop hnon hgood.1 hgoodLimit
  have hballFinite : volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) < ⊤ :=
    (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y r).measure_lt_top
  let mu : Measure (PParabolic.Space n) := volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)
  have hmuFinite : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr hballFinite.ne
  have hquadMu :
      (∫ x, (max (k-u (x,tau)) 0)^2 ∂mu) ≤
        (1-gamma/2)*k^2*(mu Set.univ).toReal := by
    simpa [mu, Measure.restrict_apply_univ] using hquad
  have hmeasure :=
    @PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_level_measure_of_quadratic_energy
      (PParabolic.Space n) inferInstance mu hmuFinite (fun x => u (x,tau)) gamma k
      hg hg1 hk hterminal.1 hterminal.2 hquadMu
  have hmuSet : mu {x | gamma*k/8 < u (x,tau)} =
      volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ gamma*k/8 < u (x,tau)} := by
    dsimp only [mu]
    rw [Measure.restrict_apply' (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y r).measurableSet]
    congr 1
    ext x
    exact and_comm
  have hmeasureSource :
      ENNReal.ofReal (gamma/8)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ gamma*k/8 < u (x,tau)} := by
    simpa only [mu, Measure.restrict_apply_univ, hmuSet] using hmeasure
  have hquadMu' :
      (∫ x, (max (k-u (x,tau)) 0)^2
          ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)) ≤
        (1-gamma/2)*k^2*
          ((volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)) Set.univ).toReal := by
    simpa only [mu] using hquadMu
  exact ⟨
    ⟨heps, hepsr, hepsrp, hτs, hkpow, hgamk, hk2, h5pow, hCinv, hinvpow,
      herrorDisplay, herrorQuarter⟩,
    ⟨⟨hendDisplay, hquad⟩,
      ⟨⟨hgood.1, hterminal.1, hterminal.2, hballFinite, hmuFinite, hquadMu'⟩,
        hmeasureSource⟩⟩⟩

/-- The intrinsic-time error estimate with its structural constant fixed
independently of the source data. -/
private theorem dr5_intrinsic_time_error_claim (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ 4*A*(5*(n:ℝ))^p.val ≤ C ∧
    ∀ (r k gamma s : ℝ) (y : PParabolic.Space n),
      0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n), IsOpen U →
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ
        Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C)) ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
      ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ k < u (x,s)} →
      ∀ tau : ℝ, tau ∈ Ioo s
          (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) →
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
        let eps : ℝ := gamma/(5*(n:ℝ))
        0 < eps ∧ 0 < eps*r ∧ 0 < (eps*r)^p.val ∧ 0 < tau-s ∧
          0 < k^p.val ∧ 0 < gamma*k^2 ∧
          0 < k^2 ∧ 0 < (5*(n:ℝ))^p.val ∧ 0 < C⁻¹ ∧
          0 < (eps*r)^(-p.val) ∧
          A*k^p.val*(tau-s)*(eps*r)^(-p.val) ≤
            A*(5*(n:ℝ))^p.val*C⁻¹*gamma*k^2 ∧
          A*(5*(n:ℝ))^p.val*C⁻¹*gamma*k^2 ≤ gamma/4*k^2 := by
  obtain ⟨A, C, hA, hC, hCbound, hstep⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr5_source_paragraph_composition n hn p
  refine ⟨A, C, hA, hC, hCbound, ?_⟩
  intro r k gamma s y hr hk hg hg1 U u G hU hcover hweak hnon hs hdonor tau htau hgood
  exact (hstep r k gamma s y hr hk hg hg1 U u G hU hcover hweak hnon hs hdonor
    tau htau hgood).1

/-- The quadratic-energy measure estimate for the terminal slice, including
the positive-level fraction and its hypotheses. -/
private theorem dr5_quadratic_energy_measure_claim (n : ℕ) (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ 4*A*(5*(n:ℝ))^p.val ≤ C ∧
    ∀ (r k gamma s : ℝ) (y : PParabolic.Space n),
      0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n), IsOpen U →
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ
        Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C)) ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
      ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ k < u (x,s)} →
      ∀ tau : ℝ, tau ∈ Ioo s
          (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) →
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
        ((MemLp (fun x => u (x,tau)) 2
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2))) ∧
          AEStronglyMeasurable (fun x => u (x,tau))
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)) ∧
          (∀ᵐ x ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r), 0 ≤ u (x,tau)) ∧
          volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) < ⊤ ∧
          IsFiniteMeasure (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)) ∧
          (∫ x, (max (k-u (x,tau)) 0)^2
              ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)) ≤
            (1-gamma/2)*k^2*
              ((volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall y r)) Set.univ).toReal) ∧
        ENNReal.ofReal (gamma/8)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
          volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ gamma*k/8 < u (x,tau)}) := by
  obtain ⟨A, C, hA, hC, hCbound, hstep⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr5_source_paragraph_composition n hn p
  refine ⟨A, C, hA, hC, hCbound, ?_⟩
  intro r k gamma s y hr hk hg hg1 U u G hU hcover hweak hnon hs hdonor tau htau hgood
  exact (hstep r k gamma s y hr hk hg hg1 U u G hU hcover hweak hnon hs hdonor
    tau htau hgood).2.2

/-- A positive initial level persists with the prescribed fraction on every
terminal left-L2 Lebesgue slice in the intrinsic-time interval. -/
private theorem exists_positive_level_persistence_all_ranges (n : ℕ) (hn : 1 ≤ n)
    (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r k gamma s : ℝ) (y : PParabolic.Space n),
      0 < r → 0 < k → 0 < gamma → gamma ≤ 1 →
      ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n), IsOpen U →
      (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ×ˢ
        Ioo s (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C)) ⊆ U →
      PParabolic.IsWeakSupersolutionWith p U u G →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u s 1 →
      ENNReal.ofReal gamma * volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ k < u (x,s)} →
      ∀ tau : ℝ, tau ∈ Ioo s
          (s+k^(2-p.val)*gamma^(p.val+1)*r^p.val/C) →
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)) u tau (-1) →
        ENNReal.ofReal (gamma/8)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
          volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ gamma*k/8 < u (x,tau)} := by
  obtain ⟨A, C, hA, hC, hCbound, hstep⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr5_source_paragraph_composition n hn p
  refine ⟨C, hC, ?_⟩
  intro r k gamma s y hr hk hg hg1 U u G hU hcover hweak hnon hs hdonor tau htau hgood
  exact (hstep r k gamma s y hr hk hg hg1 U u G hU hcover hweak hnon hs hdonor
    tau htau hgood).2.2.2

end Wiener.Resolutivity.Regularity
