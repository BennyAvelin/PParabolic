/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Euclidean
public import PParabolic.Analysis.Exponent
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.Predicate
import PParabolic.Regularity.Continuity.RawToWeak
import PParabolic.Regularity.Continuity.IntrinsicOscillationContraction
import PParabolic.Regularity.Continuity.IterationGeometry
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

namespace Wiener.Resolutivity.Regularity

private theorem iteration_geometry_data {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n) :
        ∃ KD β θ σ q K : ℝ,
      ((0 < KD ∧ β ∈ Ioo 0 1 ∧ θ ∈ Ioo 0 1 ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
        ∀ (y : PParabolic.Space n) (e m r ω : ℝ), 0 < r → 0 < ω →
        closure ({x : PParabolic.Space n | ‖x-y‖ < 16*r}) ×ˢ
            Icc (e - KD*ω^(2-p.val)*r^p.val) e ⊆ U →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ‖x-y‖ < 16*r} ×ˢ Ioo (e - KD*ω^(2-p.val)*r^p.val) e),
          m ≤ u z ∧ u z ≤ m+ω) →
        ∃ m' : ℝ,
          ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ‖x-y‖ < 2*r} ×ˢ Ioo (e - β*(KD*ω^(2-p.val)*r^p.val)) e),
            m' ≤ u z ∧ u z ≤ m' + θ*ω) ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
        ∀ (y : PParabolic.Space n) (e m r ω : ℝ), 0 < r → 0 < ω →
        closure ({x : PParabolic.Space n | ‖x-y‖ < 16*r}) ×ˢ
            Icc (e - KD*ω^(2-p.val)*r^p.val) e ⊆ U →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ‖x-y‖ < 16*r} ×ˢ Ioo (e - KD*ω^(2-p.val)*r^p.val) e),
          u z = m) →
        ∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ‖x-y‖ < 2*r} ×ˢ Ioo (e - β*(KD*ω^(2-p.val)*r^p.val)) e),
          u z = m))) ∧
      ((0 < σ ∧ σ < (1/(2*Real.sqrt (n : ℝ)))/4 ∧ 8*σ < 1 ∧
      θ^(2-p.val)*σ^p.val < min β (1/2 : ℝ) ∧
      q = p.val + (2-p.val)*Real.log θ/Real.log σ ∧ 1 < q ∧
      K = KD*(1/(2*Real.sqrt (n : ℝ)))^p.val ∧
      (∀ (R0 ω0 top : ℝ) (y : PParabolic.Space n), 0 < R0 → 0 < ω0 →
        let Rj : ℕ → ℝ := fun j => σ^j*R0
        let ωj : ℕ → ℝ := fun j => θ^j*ω0
        let Hj : ℕ → ℝ := fun j => K*(ωj j)^(2-p.val)*(Rj j)^p.val
        (∀ j : ℕ,
          Hj j = Hj 0*(θ^(2-p.val)*σ^p.val)^j ∧
          Hj j = Hj 0*σ^((j : ℝ)*q)) ∧
        (∀ j : ℕ,
          closure {x : PParabolic.Space n |
            ‖x-y‖ < 16*(1/(2*Real.sqrt (n : ℝ)))*(Rj j)} ×ˢ
              Icc (top-Hj j) top ⊆
          closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj j)} ×ˢ
              Icc (top-Hj j) top) ∧
        (∀ j : ℕ,
          {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj (j+1))} ×ˢ
              Icc (top-Hj (j+1)) top ⊆
          {x : PParabolic.Space n | ‖x-y‖ < 2*(1/(2*Real.sqrt (n : ℝ)))*(Rj j)} ×ˢ
              Icc (top-β*(Hj j)) top)))) := by
  rcases PParabolic.Regularity.Internal.Resolutivity.Regularity.dr_iteration_geometry (hn := hn) (p := p) with
    ⟨KD, β, θ, cGeom, σ, ρ, q, K, hKD, hβ0, hβ1, hθ0, hθ1,
      hcGeom, hcGeomPos, hσ, hσcGeom, hσ8, hρEq, hρMin, hq, hq1,
      hKGeom, hDR9Body, hScaleGeom, hCubeOuterGeom,
      hEuclideanBallInCubeGeom, hIterationsGeom⟩
  let c : ℝ := 1/(2*Real.sqrt (n : ℝ))
  have hcGeom' : cGeom = c := by simpa [c] using hcGeom
  have hβ : β ∈ Ioo 0 1 := ⟨hβ0, hβ1⟩
  have hθ : θ ∈ Ioo 0 1 := ⟨hθ0, hθ1⟩
  have hρ : θ^(2-p.val)*σ^p.val < min β (1/2 : ℝ) := by
    simpa only [hρEq] using hρMin
  have hK : K = KD*(1/(2*Real.sqrt (n : ℝ)))^p.val := by
    simpa only [hcGeom] using hKGeom
  have hcubeEq (r : ℝ) (hr : 0 < r) (y : PParabolic.Space n) :
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube r y = {x : PParabolic.Space n | ‖x-y‖ < r} := by
    rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn hr y]
    ext x
    change dist x y < r ↔ ‖x-y‖ < r
    simp only [dist_eq_norm]
  have hDR9step : ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
      ∀ (y : PParabolic.Space n) (e m r ω : ℝ), 0 < r → 0 < ω →
      closure ({x : PParabolic.Space n | ‖x-y‖ < 16*r}) ×ˢ
          Icc (e-KD*ω^(2-p.val)*r^p.val) e ⊆ U →
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ‖x-y‖ < 16*r} ×ˢ Ioo (e-KD*ω^(2-p.val)*r^p.val) e),
        m ≤ u z ∧ u z ≤ m+ω) →
      ∃ m' : ℝ,
        ∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ‖x-y‖ < 2*r} ×ˢ
            Ioo (e-β*(KD*ω^(2-p.val)*r^p.val)) e),
          m' ≤ u z ∧ u z ≤ m'+θ*ω := by
    intro U hU u hweak y e m r omega hr homega hcover houter
    have hr16 : 0 < 16*r := by positivity
    have hr2 : 0 < 2*r := by positivity
    have hcoverCube : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ
        Icc (e-KD*omega^(2-p.val)*r^p.val) e ⊆ U := by
      simpa only [hcubeEq (16*r) hr16 y] using hcover
    have hbody := hDR9Body U hU u hweak y e m r omega hr homega
    dsimp only at hbody
    rcases hbody hcoverCube with ⟨hcontract, _hzero⟩
    have houterCube : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-KD*omega^(2-p.val)*r^p.val) e),
        m ≤ u z ∧ u z ≤ m+omega := by
      simpa only [hcubeEq (16*r) hr16 y] using houter
    rcases hcontract houterCube with ⟨a, b, hwidth, habound⟩
    have hbeq : b = a+θ*omega := by linarith
    have habound' : ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ‖x-y‖ < 2*r} ×ˢ
          Ioo (e-β*(KD*omega^(2-p.val)*r^p.val)) e),
        a ≤ u z ∧ u z ≤ b := by
      simpa only [hcubeEq (2*r) hr2 y] using habound
    refine ⟨a, ?_⟩
    filter_upwards [habound'] with z hz
    exact ⟨hz.1, by simpa only [hbeq] using hz.2⟩
  have hDR9zero : ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
      ∀ (y : PParabolic.Space n) (e m r ω : ℝ), 0 < r → 0 < ω →
      closure ({x : PParabolic.Space n | ‖x-y‖ < 16*r}) ×ˢ
          Icc (e-KD*ω^(2-p.val)*r^p.val) e ⊆ U →
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ‖x-y‖ < 16*r} ×ˢ Ioo (e-KD*ω^(2-p.val)*r^p.val) e),
        u z = m) →
      ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ‖x-y‖ < 2*r} ×ˢ
          Ioo (e-β*(KD*ω^(2-p.val)*r^p.val)) e),
        u z = m := by
    intro U hU u hweak y e m r omega hr homega hcover hzero
    have hr16 : 0 < 16*r := by positivity
    have hr2 : 0 < 2*r := by positivity
    have hcoverCube : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y) ×ˢ
        Icc (e-KD*omega^(2-p.val)*r^p.val) e ⊆ U := by
      simpa only [hcubeEq (16*r) hr16 y] using hcover
    have hbody := hDR9Body U hU u hweak y e m r omega hr homega
    dsimp only at hbody
    rcases hbody hcoverCube with ⟨_, hzeroContract⟩
    have hzeroCube : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*r) y ×ˢ Ioo (e-KD*omega^(2-p.val)*r^p.val) e),
        u z = m := by
      simpa only [hcubeEq (16*r) hr16 y] using hzero
    have hresult := hzeroContract hzeroCube
    simpa only [hcubeEq (2*r) hr2 y] using hresult
  have hσc : σ < (1/(2*Real.sqrt (n : ℝ)))/4 := by
    simpa only [hcGeom] using hσcGeom
  have hGeo : ∀ (R0 ω0 top : ℝ) (y : PParabolic.Space n), 0 < R0 → 0 < ω0 →
      let Rj : ℕ → ℝ := fun j => σ^j*R0
      let ωj : ℕ → ℝ := fun j => θ^j*ω0
      let Hj : ℕ → ℝ := fun j => K*(ωj j)^(2-p.val)*(Rj j)^p.val
      (∀ j : ℕ,
        Hj j = Hj 0*(θ^(2-p.val)*σ^p.val)^j ∧
        Hj j = Hj 0*σ^((j : ℝ)*q)) ∧
      (∀ j : ℕ,
        closure {x : PParabolic.Space n |
          ‖x-y‖ < 16*(1/(2*Real.sqrt (n : ℝ)))*(Rj j)} ×ˢ
            Icc (top-Hj j) top ⊆
        closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj j)} ×ˢ
            Icc (top-Hj j) top) ∧
      (∀ j : ℕ,
        {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj (j+1))} ×ˢ
            Icc (top-Hj (j+1)) top ⊆
        {x : PParabolic.Space n | ‖x-y‖ < 2*(1/(2*Real.sqrt (n : ℝ)))*(Rj j)} ×ˢ
            Icc (top-β*(Hj j)) top) := by
    intro R0 omega0 top y hR0 homega0
    dsimp only
    let Rj : ℕ → ℝ := fun j => σ^j*R0
    let omegaj : ℕ → ℝ := fun j => θ^j*omega0
    let Hj : ℕ → ℝ := fun j => K*(omegaj j)^(2-p.val)*(Rj j)^p.val
    rcases hIterationsGeom R0 omega0 hR0 homega0 y top with
      ⟨hclockData, _houterInitial, _houterU, hnextIter⟩
    have hRjPos (j : ℕ) : 0 < Rj j := by
      dsimp [Rj]
      exact mul_pos (pow_pos hσ _) hR0
    have hωjPos (j : ℕ) : 0 < omegaj j := by
      dsimp [omegaj]
      exact mul_pos (pow_pos hθ0 _) homega0
    have hKPos : 0 < K := by rw [hK]; positivity
    have hHjPos (j : ℕ) : 0 < Hj j := by
      dsimp [Hj]
      positivity
    have hClock : ∀ j : ℕ,
        Hj j = Hj 0*(θ^(2-p.val)*σ^p.val)^j ∧
        Hj j = Hj 0*σ^((j : ℝ)*q) := by
      intro j
      rcases hclockData j with ⟨_hscaleClock, hρClock, hratioClock⟩
      constructor
      · simpa only [hρEq] using hρClock
      · have hRjRatio : Rj j / R0 = σ^j := by
          dsimp [Rj]
          field_simp [hR0.ne']
        have hpow : (σ^j)^q = σ^((j : ℝ)*q) := by
          calc
            (σ^j)^q = (σ^(j : ℝ))^q := by rw [← Real.rpow_natCast]
            _ = σ^((j : ℝ)*q) := by rw [← Real.rpow_mul hσ.le]
        calc
          Hj j = Hj 0*(Rj j/R0)^q := hratioClock
          _ = Hj 0*(σ^j)^q := by rw [hRjRatio]
          _ = Hj 0*σ^((j : ℝ)*q) := by rw [hpow]
    have hOuterGeo : ∀ j : ℕ,
        closure {x : PParabolic.Space n | ‖x-y‖ < 16*c*(Rj j)} ×ˢ Icc (top-Hj j) top ⊆
          closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj j)} ×ˢ
            Icc (top-Hj j) top := by
      intro j
      have hgeom := hCubeOuterGeom (Rj j) y (hRjPos j)
      have hCubeEq : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*(cGeom*(Rj j))) y =
          {x : PParabolic.Space n | ‖x-y‖ < 16*c*(Rj j)} := by
        have hradius : 16*(cGeom*(Rj j)) = 16*c*(Rj j) := by
          rw [hcGeom']
          ring
        calc
          PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*(cGeom*(Rj j))) y =
              {x : PParabolic.Space n | ‖x-y‖ < 16*(cGeom*(Rj j))} :=
            hcubeEq _ (by positivity) y
          _ = {x : PParabolic.Space n | ‖x-y‖ < 16*c*(Rj j)} := by rw [hradius]
      have hspatial : closure {x : PParabolic.Space n | ‖x-y‖ < 16*c*(Rj j)} ⊆
          closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj j)} := by
        simpa only [hCubeEq] using hgeom
      exact Set.prod_mono hspatial (Set.Subset.rfl)
    have hHsucc (j : ℕ) : Hj (j+1) = Hj j*(θ^(2-p.val)*σ^p.val) := by
      rw [(hClock (j+1)).1, (hClock j).1, pow_succ]
      ring
    have hTimeFit (j : ℕ) : Hj (j+1) < β*Hj j := by
      have hρβ : θ^(2-p.val)*σ^p.val < β :=
        lt_of_lt_of_le hρ (min_le_left _ _)
      calc
        Hj (j+1) = Hj j*(θ^(2-p.val)*σ^p.val) := hHsucc j
        _ < Hj j*β := mul_lt_mul_of_pos_left hρβ (hHjPos j)
        _ = β*Hj j := by ring
    have hRjSucc (j : ℕ) : Rj (j+1) = σ*Rj j := by
      dsimp [Rj]
      rw [pow_succ]
      ring
    have hNextGeo : ∀ j : ℕ,
        {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj (j+1))} ×ˢ
            Icc (top-Hj (j+1)) top ⊆
        {x : PParabolic.Space n | ‖x-y‖ < 2*c*(Rj j)} ×ˢ
            Icc (top-β*(Hj j)) top := by
      intro j
      have hspaceRaw := hEuclideanBallInCubeGeom (Rj j) y (hRjPos j)
      have hreceiverEq : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*(cGeom*(Rj j))) y =
          {x : PParabolic.Space n | ‖x-y‖ < 2*c*(Rj j)} := by
        have hradius : 2*(cGeom*(Rj j)) = 2*c*(Rj j) := by
          rw [hcGeom']
          ring
        calc
          PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (2*(cGeom*(Rj j))) y =
              {x : PParabolic.Space n | ‖x-y‖ < 2*(cGeom*(Rj j))} :=
            hcubeEq _ (by positivity) y
          _ = {x : PParabolic.Space n | ‖x-y‖ < 2*c*(Rj j)} := by rw [hradius]
      have hspace : {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj (j+1))} ⊆
          {x : PParabolic.Space n | ‖x-y‖ < 2*c*(Rj j)} := by
        have hradius : 8*σ*(Rj j) = 8*(Rj (j+1)) := by
          rw [hRjSucc j]
          ring
        simpa only [hradius, hreceiverEq] using hspaceRaw
      have htime : Icc (top-Hj (j+1)) top ⊆ Icc (top-β*(Hj j)) top := by
        intro t ht
        exact ⟨le_of_lt ((sub_lt_sub_left (hTimeFit j) top).trans_le ht.1), ht.2⟩
      exact Set.prod_mono hspace htime
    exact ⟨hClock, hOuterGeo, hNextGeo⟩
  refine Exists.intro KD ?_
  refine Exists.intro β ?_
  refine Exists.intro θ ?_
  refine Exists.intro σ ?_
  refine Exists.intro q ?_
  refine Exists.intro K ?_
  constructor
  · refine ⟨hKD, ?_⟩
    refine ⟨hβ, ?_⟩
    refine ⟨hθ, ?_⟩
    exact ⟨hDR9step, hDR9zero⟩
  · refine ⟨hσ, ?_⟩
    refine ⟨hσc, ?_⟩
    refine ⟨hσ8, ?_⟩
    refine ⟨hρ, ?_⟩
    refine ⟨hq, ?_⟩
    refine ⟨hq1, ?_⟩
    exact ⟨hK, hGeo⟩

private theorem iteration_step_from_geometry {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n) :
    ∃ KD β θ σ q K : ℝ,
      ((0 < KD ∧ β ∈ Ioo 0 1 ∧ θ ∈ Ioo 0 1 ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
        ∀ (y : PParabolic.Space n) (e m r ω : ℝ), 0 < r → 0 < ω →
        closure ({x : PParabolic.Space n | ‖x-y‖ < 16*r}) ×ˢ
            Icc (e - KD*ω^(2-p.val)*r^p.val) e ⊆ U →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ‖x-y‖ < 16*r} ×ˢ Ioo (e - KD*ω^(2-p.val)*r^p.val) e),
          m ≤ u z ∧ u z ≤ m+ω) →
        ∃ m' : ℝ,
          ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ‖x-y‖ < 2*r} ×ˢ Ioo (e - β*(KD*ω^(2-p.val)*r^p.val)) e),
            m' ≤ u z ∧ u z ≤ m' + θ*ω) ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
        ∀ (y : PParabolic.Space n) (e m r ω : ℝ), 0 < r → 0 < ω →
        closure ({x : PParabolic.Space n | ‖x-y‖ < 16*r}) ×ˢ
            Icc (e - KD*ω^(2-p.val)*r^p.val) e ⊆ U →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ‖x-y‖ < 16*r} ×ˢ Ioo (e - KD*ω^(2-p.val)*r^p.val) e),
          u z = m) →
        ∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ‖x-y‖ < 2*r} ×ˢ Ioo (e - β*(KD*ω^(2-p.val)*r^p.val)) e),
          u z = m))) ∧
      ((0 < σ ∧ σ < (1/(2*Real.sqrt (n : ℝ)))/4 ∧ 8*σ < 1 ∧
      θ^(2-p.val)*σ^p.val < min β (1/2 : ℝ) ∧
      q = p.val + (2-p.val)*Real.log θ/Real.log σ ∧ 1 < q ∧
      K = KD*(1/(2*Real.sqrt (n : ℝ)))^p.val ∧
      (∀ (R0 ω0 top : ℝ) (y : PParabolic.Space n), 0 < R0 → 0 < ω0 →
        let Rj : ℕ → ℝ := fun j => σ^j*R0
        let ωj : ℕ → ℝ := fun j => θ^j*ω0
        let Hj : ℕ → ℝ := fun j => K*(ωj j)^(2-p.val)*(Rj j)^p.val
        (∀ j : ℕ,
          Hj j = Hj 0*(θ^(2-p.val)*σ^p.val)^j ∧
          Hj j = Hj 0*σ^((j : ℝ)*q)) ∧
        (∀ j : ℕ,
          closure {x : PParabolic.Space n |
            ‖x-y‖ < 16*(1/(2*Real.sqrt (n : ℝ)))*(Rj j)} ×ˢ
              Icc (top-Hj j) top ⊆
          closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj j)} ×ˢ
              Icc (top-Hj j) top) ∧
        (∀ j : ℕ,
          {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj (j+1))} ×ˢ
              Icc (top-Hj (j+1)) top ⊆
          {x : PParabolic.Space n | ‖x-y‖ < 2*(1/(2*Real.sqrt (n : ℝ)))*(Rj j)} ×ˢ
              Icc (top-β*(Hj j)) top)))) ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ u : PParabolic.Space n × ℝ → ℝ,
        ∀ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G →
        ∀ (y : PParabolic.Space n) (e R ω m : ℝ), 0 < R → 0 < ω →
        let c : ℝ := 1/(2*Real.sqrt (n : ℝ))
        let H : ℝ := K*ω^(2-p.val)*R^p.val
        let Hnext : ℝ := K*(θ*ω)^(2-p.val)*(σ*R)^p.val
        let Rj : ℕ → ℝ := fun j => σ^j*R
        let ωj : ℕ → ℝ := fun j => θ^j*ω
        let Hj : ℕ → ℝ := fun j => K*(ωj j)^(2-p.val)*(Rj j)^p.val
        (closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R} ×ˢ Icc (e-H) e ⊆ U) →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R} ×ˢ Ioo (e-H) e),
          m ≤ u z ∧ u z ≤ m+ω) →
        ((closure ({x : PParabolic.Space n | ‖x-y‖ < 16*c*R}) ×ˢ Icc (e-H) e ⊆ U) ∧
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ‖x-y‖ < 16*c*R} ×ˢ Ioo (e-H) e),
          m ≤ u z ∧ u z ≤ m+ω) ∧
        Hnext < β*H ∧
        ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(σ*R)} ×ˢ Ioo (e-Hnext) e ⊆
          {x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ×ˢ Ioo (e-β*H) e) ∧
        ∃ m' : ℝ,
          (m'+θ*ω)-m' = θ*ω ∧
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ×ˢ Ioo (e-β*H) e),
            m' ≤ u z ∧ u z ≤ m'+θ*ω) ∧
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(σ*R)} ×ˢ Ioo (e-Hnext) e),
            m' ≤ u z ∧ u z ≤ m'+θ*ω)) ∧
        (∃ mseq : ℕ → ℝ,
          mseq 0 = m ∧
          (∀ j : ℕ, (mseq (j+1)+θ*ωj j)-mseq (j+1) = θ*ωj j) ∧
          ∃ N : Set (PParabolic.Space n × ℝ), volume N = 0 ∧
            ∀ z, z ∉ N → ∀ j : ℕ,
              (z ∈ ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj j)} ×ˢ Ioo (e-Hj j) e) →
                mseq j ≤ u z ∧ u z ≤ mseq j+ωj j) ∧
              (z ∈ ({x : PParabolic.Space n | ‖x-y‖ < 16*c*(Rj j)} ×ˢ Ioo (e-Hj j) e) →
                mseq j ≤ u z ∧ u z ≤ mseq j+ωj j) ∧
              (z ∈ ({x : PParabolic.Space n | ‖x-y‖ < 2*c*(Rj j)} ×ˢ Ioo (e-β*(Hj j)) e) →
                mseq (j+1) ≤ u z ∧ u z ≤ mseq (j+1)+θ*ωj j) ∧
              (z ∈ ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj (j+1))} ×ˢ Ioo (e-Hj (j+1)) e) →
                mseq (j+1) ≤ u z ∧ u z ≤ mseq (j+1)+θ*ωj j))  := by
  rcases iteration_geometry_data p hn with
    ⟨KD, β, θ, σ, q, K, hDR9data, hGeodata⟩
  rcases hDR9data with ⟨hKD, hβ, hθ, hDR9step, hDR9zero⟩
  rcases hGeodata with ⟨hσ, hσc, hσ8, hρ, hq, hq1, hK, hGeo⟩
  refine Exists.intro KD ?_
  refine Exists.intro β ?_
  refine Exists.intro θ ?_
  refine Exists.intro σ ?_
  refine Exists.intro q ?_
  refine Exists.intro K ?_
  constructor
  · refine ⟨hKD, ?_⟩
    refine ⟨hβ, ?_⟩
    refine ⟨hθ, ?_⟩
    exact ⟨hDR9step, hDR9zero⟩
  · constructor
    · refine ⟨hσ, ?_⟩
      refine ⟨hσc, ?_⟩
      refine ⟨hσ8, ?_⟩
      refine ⟨hρ, ?_⟩
      refine ⟨hq, ?_⟩
      refine ⟨hq1, ?_⟩
      exact ⟨hK, hGeo⟩
    · intro U hU u G hRaw y e R ω m hR hω
      dsimp only
      intro hOuter hCurrent
      let c : ℝ := 1/(2*Real.sqrt (n : ℝ))
      have stepAt : ∀ (R ω m : ℝ), 0 < R → 0 < ω →
          (closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R} ×ˢ
            Icc (e-K*ω^(2-p.val)*R^p.val) e ⊆ U) →
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R} ×ˢ
              Ioo (e-K*ω^(2-p.val)*R^p.val) e), m ≤ u z ∧ u z ≤ m+ω) →
          (closure ({x : PParabolic.Space n | ‖x-y‖ < 16*c*R}) ×ˢ
            Icc (e-K*ω^(2-p.val)*R^p.val) e ⊆ U) ∧
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ‖x-y‖ < 16*c*R} ×ˢ Ioo (e-K*ω^(2-p.val)*R^p.val) e),
            m ≤ u z ∧ u z ≤ m+ω) ∧
          K*(θ*ω)^(2-p.val)*(σ*R)^p.val < β*(K*ω^(2-p.val)*R^p.val) ∧
          ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(σ*R)} ×ˢ
            Ioo (e-K*(θ*ω)^(2-p.val)*(σ*R)^p.val) e ⊆
            {x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ×ˢ
              Ioo (e-β*(K*ω^(2-p.val)*R^p.val)) e) ∧
          (closure {x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ×ˢ
            Icc (e-β*(K*ω^(2-p.val)*R^p.val)) e ⊆ U) ∧
          ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(σ*R)} ⊆
            {x : PParabolic.Space n | ‖x-y‖ < 2*c*R}) ∧
          ∃ m' : ℝ,
            (m'+θ*ω)-m' = θ*ω ∧
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ×ˢ
                Ioo (e-β*(K*ω^(2-p.val)*R^p.val)) e), m' ≤ u z ∧ u z ≤ m'+θ*ω) ∧
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(σ*R)} ×ˢ
                Ioo (e-K*(θ*ω)^(2-p.val)*(σ*R)^p.val) e),
              m' ≤ u z ∧ u z ≤ m'+θ*ω) := by
        intro R ω m hR hω hOuter hCurrent
        let c : ℝ := 1/(2*Real.sqrt (n : ℝ))
        let H : ℝ := K*ω^(2-p.val)*R^p.val
        let Hnext : ℝ := K*(θ*ω)^(2-p.val)*(σ*R)^p.val
        have hnpos : (0 : ℝ) < (n : ℝ) := by
          exact_mod_cast (by omega : 0 < n)
        have hc : 0 < c := by
          dsimp [c]
          positivity
        have hKpos : 0 < K := by
          rw [hK]
          positivity
        have hH : 0 < H := by
          dsimp [H]
          positivity
        have hGeoData := hGeo R ω e y hR hω
        rcases hGeoData with ⟨hClock, hOuterGeo, hNextGeo⟩
        have hCubeToOuter : {x : PParabolic.Space n | ‖x-y‖ < 16*c*R} ⊆
            {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R} := by
          intro x hx
          have hdist : ‖x-y‖ < 16*c*R := hx
          have hsmall : ‖x-y‖/(16*c) < R := by
            apply (div_lt_iff₀ (by positivity : 0 < 16*c)).2
            nlinarith
          let R' : ℝ := (‖x-y‖/(16*c)+R)/2
          have hR'pos : 0 < R' := by
            dsimp [R']
            positivity
          have hR'lt : R' < R := by
            dsimp [R']
            linarith
          have hdistR' : ‖x-y‖ < 16*c*R' := by
            dsimp [R']
            have hden : 0 < 16*c := by positivity
            have heq : 16*c*(‖x-y‖/(16*c)) = ‖x-y‖ := by
              field_simp [hden.ne']
            nlinarith
          have hxR' : x ∈ {x : PParabolic.Space n | ‖x-y‖ < 16*c*R'} := hdistR'
          have hGeoR' := hGeo R' ω e y hR'pos hω
          rcases hGeoR' with ⟨_, hOuterR', _⟩
          have hxcl : x ∈ closure ({x : PParabolic.Space n | ‖x-y‖ < 16*c*R'}) := subset_closure hxR'
          have htop : e ∈ Icc (e-(K*ω^(2-p.val)*(R')^p.val)) e := by
            constructor
            · have hpos : 0 < K*ω^(2-p.val)*(R')^p.val := by positivity
              linarith
            · exact le_rfl
          have hOuterR'0 : closure ({x : PParabolic.Space n | ‖x-y‖ < 16*c*R'}) ×ˢ
              Icc (e-K*ω^(2-p.val)*(R')^p.val) e ⊆
              closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R'} ×ˢ
                Icc (e-K*ω^(2-p.val)*(R')^p.val) e := by
            simpa [c, pow_zero] using hOuterR' 0
          have hpointIn : (x,e) ∈ closure ({x : PParabolic.Space n | ‖x-y‖ < 16*c*R'}) ×ˢ
              Icc (e-K*ω^(2-p.val)*(R')^p.val) e := ⟨hxcl, htop⟩
          have hpointOut := hOuterR'0 hpointIn
          have hballcl : x ∈ closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R'} := hpointOut.1
          have hcont : Continuous (fun z : PParabolic.Space n => PParabolic.spatialLength (z-y)) := by
            have hEq : (fun z : PParabolic.Space n => PParabolic.spatialLength (z-y)) =
                fun z => ‖PParabolic.HilbertVec.ofVecL n (z-y)‖ := by
              funext z
              rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply]
            rw [hEq]
            exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp
              (continuous_id.sub continuous_const)).norm
          have hclosed : IsClosed {z : PParabolic.Space n | PParabolic.spatialLength (z-y) ≤ 8*R'} :=
            isClosed_le hcont continuous_const
          have hballSubset : {z : PParabolic.Space n | PParabolic.spatialLength (z-y) < 8*R'} ⊆
              {z : PParabolic.Space n | PParabolic.spatialLength (z-y) ≤ 8*R'} := by
            intro z hz
            change PParabolic.spatialLength (z-y) < 8*R' at hz
            exact hz.le
          have hballle : PParabolic.spatialLength (x-y) ≤ 8*R' :=
            (closure_minimal hballSubset hclosed) hballcl
          exact lt_of_le_of_lt hballle (by linarith)
        have hOuterCube : closure ({x : PParabolic.Space n | ‖x-y‖ < 16*c*R}) ×ˢ Icc (e-H) e ⊆ U := by
          intro z hz
          have hzGeoInput : z ∈ closure {x : PParabolic.Space n |
              ‖x-y‖ < 16*(1/(2*Real.sqrt (n : ℝ)))*(σ^0*R)} ×ˢ
              Icc (e-(K*(θ^0*ω)^(2-p.val)*(σ^0*R)^p.val)) e := by
            simpa [c, H, pow_zero] using hz
          have hzGeo := hOuterGeo 0 hzGeoInput
          have hzOuter : z ∈ closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R} ×ˢ Icc (e-H) e := by
            simpa [H, pow_zero] using hzGeo
          exact hOuter hzOuter
        have hCurrentCube : ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ‖x-y‖ < 16*c*R} ×ˢ Ioo (e-H) e),
            m ≤ u z ∧ u z ≤ m+ω := by
          have hsub : {x : PParabolic.Space n | ‖x-y‖ < 16*c*R} ×ˢ Ioo (e-H) e ⊆
              {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R} ×ˢ Ioo (e-H) e :=
            Set.prod_mono hCubeToOuter (Set.Subset.rfl)
          exact hCurrent.filter_mono
            (ae_mono (Measure.restrict_mono hsub le_rfl))
        have hHnextPos : 0 < Hnext := by
          have hθω : 0 < θ*ω := mul_pos hθ.1 hω
          have hσR : 0 < σ*R := mul_pos hσ hR
          dsimp [Hnext]
          positivity
        have hH1ratio : Hnext = H*(θ^(2-p.val)*σ^p.val) := by
          have h := hClock 1
          simpa [H, Hnext, pow_one] using h.1
        have hρβ : θ^(2-p.val)*σ^p.val < β := lt_of_lt_of_le hρ (min_le_left _ _)
        have hTimeFit : Hnext < β*H := by
          rw [hH1ratio]
          calc
            H*(θ^(2-p.val)*σ^p.val) < H*β := mul_lt_mul_of_pos_left hρβ hH
            _ = β*H := by ring
        have hNextGeo0 : {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(σ*R)} ×ˢ
            Icc (e-Hnext) e ⊆ {x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ×ˢ Icc (e-β*H) e := by
          have hEq : 2*c*R = 2*(1/(2*Real.sqrt (n : ℝ)))*(σ^0*R) := by
            dsimp [c]
            ring
          simpa [H, Hnext, pow_one, hEq] using hNextGeo 0
        have hNextOpen : {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(σ*R)} ×ˢ Ioo (e-Hnext) e ⊆
            {x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ×ˢ Ioo (e-β*H) e := by
          intro z hz
          have hzIcc : z ∈ {x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ×ˢ Icc (e-β*H) e :=
            hNextGeo0 ⟨hz.1, ⟨hz.2.1.le, hz.2.2.le⟩⟩
          have hlow : e-β*H < e-Hnext := by linarith [hTimeFit]
          have htime : z.2 ∈ Ioo (e-β*H) e := ⟨by linarith [hz.2.1], hz.2.2⟩
          exact ⟨hzIcc.1, htime⟩
        have hreceiverSub : {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(σ*R)} ×ˢ Ioo (e-Hnext) e ⊆
              {x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ×ˢ Ioo (e-β*H) e := hNextOpen
        have hscale : KD*ω^(2-p.val)*(c*R)^p.val = H := by
          calc
            KD*ω^(2-p.val)*(c*R)^p.val = KD*ω^(2-p.val)*(c^p.val*R^p.val) := by
              rw [Real.mul_rpow hc.le hR.le]
            _ = (KD*c^p.val)*ω^(2-p.val)*R^p.val := by ring
            _ = K*ω^(2-p.val)*R^p.val := by rw [← hK]
            _ = H := rfl
        have hsourceCube : closure ({x : PParabolic.Space n | ‖x-y‖ < 16*(c*R)}) ×ˢ
            Icc (e-KD*ω^(2-p.val)*(c*R)^p.val) e ⊆ U := by
          simpa only [mul_assoc, hscale] using hOuterCube
        have hsourceBound : ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ‖x-y‖ < 16*(c*R)} ×ˢ Ioo (e-KD*ω^(2-p.val)*(c*R)^p.val) e),
            m ≤ u z ∧ u z ≤ m+ω := by
          simpa only [mul_assoc, hscale] using hCurrentCube
        have hweak : PParabolic.IsWeakSolution p U u :=
          (PParabolic.Regularity.Internal.LocalEnergy.Weak.raw_homogeneous_to_weak_solution_with_gradient p U u G hRaw).1
        have hcr : 0 < c*R := mul_pos hc hR
        obtain ⟨m', hm'⟩ := hDR9step U hU u hweak y e m (c*R) ω hcr hω
          hsourceCube hsourceBound
        have hreceiverEquality : 2*(c*R) = 2*c*R := by ring
        have hmReceiver : ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ×ˢ Ioo (e-β*H) e),
            m' ≤ u z ∧ u z ≤ m'+θ*ω := by
          simpa only [hreceiverEquality, hscale] using hm'
        have hnextAE : ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(σ*R)} ×ˢ Ioo (e-Hnext) e),
            m' ≤ u z ∧ u z ≤ m'+θ*ω :=
          hmReceiver.filter_mono (ae_mono (Measure.restrict_mono hreceiverSub le_rfl))
        have hReceiverDomain :
            closure {x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ×ˢ Icc (e-β*H) e ⊆ U := by
          have hRad : 2*c*R < 16*c*R := by nlinarith [hc, hR]
          have hCubeSub : {x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ⊆
              {x : PParabolic.Space n | ‖x-y‖ < 16*c*R} := by
            intro x hx
            exact lt_trans hx hRad
          have hTimeSub : Icc (e-β*H) e ⊆ Icc (e-H) e := by
            intro t ht
            constructor
            · have hβH : β*H < H := by
                simpa only [one_mul] using mul_lt_mul_of_pos_right hβ.2 hH
              have hlow : e-H < e-β*H := by nlinarith [hβH]
              exact (le_of_lt hlow).trans ht.1
            · exact ht.2
          have hCubeClosureSub :
              closure {x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ⊆
                closure {x : PParabolic.Space n | ‖x-y‖ < 16*c*R} :=
            closure_mono hCubeSub
          intro z hz
          apply hOuterCube
          exact ⟨hCubeClosureSub hz.1, hTimeSub hz.2⟩
        have hNextSpatial : {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(σ*R)} ⊆
            {x : PParabolic.Space n | ‖x-y‖ < 2*c*R} := by
          intro x hx
          have hmid : e-Hnext/2 ∈ Ioo (e-Hnext) e := by
            constructor <;> linarith [hHnextPos]
          have hmem : (x,e-Hnext/2) ∈
              {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(σ*R)} ×ˢ Ioo (e-Hnext) e :=
            ⟨hx, hmid⟩
          exact (hNextOpen hmem).1
        refine ⟨hOuterCube, hCurrentCube, hTimeFit, hNextOpen, hReceiverDomain,
          hNextSpatial, ?_⟩
        exact ⟨m', by ring, hmReceiver, hnextAE⟩


      have hbase := stepAt R ω m hR hω hOuter hCurrent
      rcases hbase with ⟨hOuterCube, hCurrentCube, hTimeFit, hNextOpen,
        hReceiverDomain, hNextSpatial, hBaseInterval⟩
      let Rj : ℕ → ℝ := fun j => σ^j*R
      let ωj : ℕ → ℝ := fun j => θ^j*ω
      let Hj : ℕ → ℝ := fun j => K*(ωj j)^(2-p.val)*(Rj j)^p.val
      let SourceSet : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
        {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj j)} ×ˢ Ioo (e-Hj j) e
      let CubeSet : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
        {x : PParabolic.Space n | ‖x-y‖ < 16*c*(Rj j)} ×ˢ Ioo (e-Hj j) e
      let ReceiverSet : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
        {x : PParabolic.Space n | ‖x-y‖ < 2*c*(Rj j)} ×ˢ Ioo (e-β*(Hj j)) e
      let NextSet : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
        {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj (j+1))} ×ˢ Ioo (e-Hj (j+1)) e
      let State : ℕ → Type := fun j => {mcur : ℝ //
        (closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj j)} ×ˢ
          Icc (e-Hj j) e ⊆ U) ∧
        (∀ᵐ z ∂volume.restrict (SourceSet j),
          mcur ≤ u z ∧ u z ≤ mcur+ωj j)}
      have hRjPos : ∀ j, 0 < Rj j := by
        intro j
        dsimp [Rj]
        exact mul_pos (pow_pos hσ _) hR
      have hωjPos : ∀ j, 0 < ωj j := by
        intro j
        dsimp [ωj]
        exact mul_pos (pow_pos hθ.1 _) hω
      have hRsucc : ∀ j : ℕ, σ*Rj j = Rj (j+1) := by
        intro j
        dsimp [Rj]
        rw [pow_succ]
        ring
      have hωsucc : ∀ j : ℕ, θ*ωj j = ωj (j+1) := by
        intro j
        dsimp [ωj]
        rw [pow_succ]
        ring
      have hHsucc : ∀ j : ℕ,
          K*(θ*ωj j)^(2-p.val)*(σ*Rj j)^p.val = Hj (j+1) := by
        intro j
        rw [hωsucc j, hRsucc j]
      have stepResult : ∀ (j : ℕ) (st : State j), ∃ mnext : ℝ,
          (closure {x : PParabolic.Space n | ‖x-y‖ < 16*c*(Rj j)} ×ˢ
            Icc (e-Hj j) e ⊆ U) ∧
          (∀ᵐ z ∂volume.restrict (CubeSet j),
            st.val ≤ u z ∧ u z ≤ st.val+ωj j) ∧
          Hj (j+1) < β*(Hj j) ∧
          NextSet j ⊆ ReceiverSet j ∧
          (closure {x : PParabolic.Space n | ‖x-y‖ < 2*c*(Rj j)} ×ˢ
            Icc (e-β*(Hj j)) e ⊆ U) ∧
          ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj (j+1))} ⊆
            {x : PParabolic.Space n | ‖x-y‖ < 2*c*(Rj j)}) ∧
          (mnext+θ*ωj j)-mnext = θ*ωj j ∧
          (∀ᵐ z ∂volume.restrict (ReceiverSet j),
            mnext ≤ u z ∧ u z ≤ mnext+θ*ωj j) ∧
          (∀ᵐ z ∂volume.restrict (NextSet j),
            mnext ≤ u z ∧ u z ≤ mnext+θ*ωj j) := by
        intro j st
        have hdom : closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj j)} ×ˢ
            Icc (e-K*(ωj j)^(2-p.val)*(Rj j)^p.val) e ⊆ U := by
          simpa [Hj] using st.property.1
        have hae : ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj j)} ×ˢ
              Ioo (e-K*(ωj j)^(2-p.val)*(Rj j)^p.val) e),
            st.val ≤ u z ∧ u z ≤ st.val+ωj j := by
          simpa [SourceSet, Hj] using st.property.2
        have hraw := stepAt (Rj j) (ωj j) st.val (hRjPos j) (hωjPos j) hdom hae
        rcases hraw with ⟨hOuterCube, hCubeAE, hTimeFit, hNextOpen,
          hReceiverDomain, hNextSpatial, hExist⟩
        rcases hExist with ⟨mnext, hwidth, hReceiverAE, hNextAE⟩
        have hHcurr : K*(ωj j)^(2-p.val)*(Rj j)^p.val = Hj j := rfl
        refine ⟨mnext, ?_, ?_, ?_, ?_, ?_, ?_, hwidth, ?_, ?_⟩
        · simpa [hHcurr] using hOuterCube
        · simpa [CubeSet, hHcurr] using hCubeAE
        · simpa [hHcurr, hHsucc j] using hTimeFit
        · have hNextOpen' := hNextOpen
          rw [hRsucc j] at hNextOpen'
          have hHsucc' : K*(θ*ωj j)^(2-p.val)*(Rj (j+1))^p.val = Hj (j+1) := by
            rw [← hRsucc j]
            exact hHsucc j
          simpa only [NextSet, ReceiverSet, hHcurr, hHsucc'] using hNextOpen'
        · simpa [hHcurr] using hReceiverDomain
        · simpa [hRsucc j] using hNextSpatial
        · simpa [ReceiverSet, hHcurr] using hReceiverAE
        · have hNextAE' := hNextAE
          rw [hRsucc j] at hNextAE'
          have hHsucc' : K*(θ*ωj j)^(2-p.val)*(Rj (j+1))^p.val = Hj (j+1) := by
            rw [← hRsucc j]
            exact hHsucc j
          simpa only [NextSet, hHsucc'] using hNextAE'
      let initial : State 0 := by
        refine ⟨m, ?_, ?_⟩
        · simpa [Rj, ωj, Hj] using hOuter
        · simpa [SourceSet, Rj, ωj, Hj] using hCurrent
      let nextState : ∀ j : ℕ, State j → State (j+1) := fun j st => by
        let result := stepResult j st
        let mnext := Classical.choose result
        let hSpec := Classical.choose_spec result
        have hTimeFit := hSpec.2.2.1
        have hReceiverDomain := hSpec.2.2.2.2.1
        have hNextSpatial := hSpec.2.2.2.2.2.1
        have hNextAE := hSpec.2.2.2.2.2.2.2.2
        have hTimeSub : Icc (e-Hj (j+1)) e ⊆ Icc (e-β*(Hj j)) e := by
          intro t ht
          constructor
          · linarith [ht.1, hTimeFit]
          · exact ht.2
        have hSpatialSub :
            closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj (j+1))} ⊆
            closure {x : PParabolic.Space n | ‖x-y‖ < 2*c*(Rj j)} :=
          closure_mono hNextSpatial
        have hDomainNext :
            closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj (j+1))} ×ˢ
              Icc (e-Hj (j+1)) e ⊆ U := by
          intro z hz
          apply hReceiverDomain
          exact ⟨hSpatialSub hz.1, hTimeSub hz.2⟩
        have hAEState : ∀ᵐ z ∂volume.restrict (SourceSet (j+1)),
            mnext ≤ u z ∧ u z ≤ mnext+ωj (j+1) := by
          simpa [mnext, SourceSet, NextSet, hωsucc j] using hNextAE
        exact ⟨mnext, hDomainNext, hAEState⟩
      let states : (j : ℕ) → State j := Nat.rec initial nextState
      let mseq : ℕ → ℝ := fun j => (states j).val
      have hstateSucc (j : ℕ) : states (j+1) = nextState j (states j) := by
        rfl
      have hmseqSucc (j : ℕ) :
          mseq (j+1) = Classical.choose (stepResult j (states j)) := by
        dsimp [mseq]
      have hSpatialCont : Continuous (fun z : PParabolic.Space n => PParabolic.spatialLength (z-y)) := by
        have hEq : (fun z : PParabolic.Space n => PParabolic.spatialLength (z-y)) =
            fun z => ‖PParabolic.HilbertVec.ofVecL n (z-y)‖ := by
          funext z
          rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply]
        rw [hEq]
        exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp
          (continuous_id.sub continuous_const)).norm
      have hNormCont : Continuous (fun z : PParabolic.Space n => ‖z-y‖) :=
        continuous_norm.comp (continuous_id.sub continuous_const)
      have hSourceMeas (j : ℕ) : MeasurableSet (SourceSet j) := by
        dsimp [SourceSet]
        exact ((isOpen_lt hSpatialCont continuous_const).prod isOpen_Ioo).measurableSet
      have hCubeMeas (j : ℕ) : MeasurableSet (CubeSet j) := by
        dsimp [CubeSet]
        exact ((isOpen_lt hNormCont continuous_const).prod isOpen_Ioo).measurableSet
      have hReceiverMeas (j : ℕ) : MeasurableSet (ReceiverSet j) := by
        dsimp [ReceiverSet]
        exact ((isOpen_lt hNormCont continuous_const).prod isOpen_Ioo).measurableSet
      have hNextMeas (j : ℕ) : MeasurableSet (NextSet j) := by
        dsimp [NextSet]
        exact ((isOpen_lt hSpatialCont continuous_const).prod isOpen_Ioo).measurableSet
      let Good : ℕ → PParabolic.Space n × ℝ → Prop := fun j z =>
        (z ∈ SourceSet j → mseq j ≤ u z ∧ u z ≤ mseq j+ωj j) ∧
        (z ∈ CubeSet j → mseq j ≤ u z ∧ u z ≤ mseq j+ωj j) ∧
        (z ∈ ReceiverSet j → mseq (j+1) ≤ u z ∧ u z ≤ mseq (j+1)+θ*ωj j) ∧
        (z ∈ NextSet j → mseq (j+1) ≤ u z ∧ u z ≤ mseq (j+1)+θ*ωj j)
      have hGoodEach : ∀ j : ℕ, ∀ᵐ z ∂volume, Good j z := by
        intro j
        have hSourceAE := (ae_restrict_iff' (hSourceMeas j)).mp (states j).property.2
        rcases Classical.choose_spec (stepResult j (states j)) with
          ⟨_hOuterCube, hCubeAE, _hTimeFit, _hNextOpen, _hReceiverDomain,
            _hNextSpatial, _hwidth, hReceiverAE, hNextAE⟩
        have hCubeAmbient := (ae_restrict_iff' (hCubeMeas j)).mp hCubeAE
        have hReceiverAmbient := (ae_restrict_iff' (hReceiverMeas j)).mp hReceiverAE
        have hNextAmbient := (ae_restrict_iff' (hNextMeas j)).mp hNextAE
        have hChooseEq : Classical.choose (stepResult j (states j)) = mseq (j+1) :=
          (hmseqSucc j).symm
        have hReceiverAmbient' : ∀ᵐ z ∂volume,
            z ∈ ReceiverSet j → mseq (j+1) ≤ u z ∧ u z ≤ mseq (j+1)+θ*ωj j := by
          rw [hChooseEq] at hReceiverAmbient
          exact hReceiverAmbient
        have hNextAmbient' : ∀ᵐ z ∂volume,
            z ∈ NextSet j → mseq (j+1) ≤ u z ∧ u z ≤ mseq (j+1)+θ*ωj j := by
          rw [hChooseEq] at hNextAmbient
          exact hNextAmbient
        filter_upwards [hSourceAE, hCubeAmbient, hReceiverAmbient', hNextAmbient']
          with z hs hc hr hn
        exact ⟨hs, hc, hr, hn⟩
      have hGoodAll : ∀ᵐ z ∂volume, ∀ j : ℕ, Good j z := (ae_all_iff).2 hGoodEach
      let N : Set (PParabolic.Space n × ℝ) := {z | ¬∀ j : ℕ, Good j z}
      have hN : volume N = 0 := by
        change volume {z : PParabolic.Space n × ℝ | ¬∀ j : ℕ, Good j z} = 0
        exact ae_iff.mp hGoodAll
      refine ⟨⟨hOuterCube, hCurrentCube, hTimeFit, hNextOpen, hBaseInterval⟩,
        ⟨mseq, ?_, ?_, N, hN, ?_⟩⟩
      · change (states 0).val = m
        change (initial).val = m
        rfl
      · intro j
        ring
      · intro z hz j
        have hzAll : ∀ j : ℕ, Good j z := by
          by_contra hnot
          exact hz hnot
        exact hzAll j


theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.exists_intrinsic_interval_step {n : ℕ} (p : PParabolic.Exponent) (_hn : 1 ≤ n) :
    ∃ KD β θ σ q K : ℝ,
      ((0 < KD ∧ β ∈ Ioo 0 1 ∧ θ ∈ Ioo 0 1 ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
        ∀ (y : PParabolic.Space n) (e m r ω : ℝ), 0 < r → 0 < ω →
        closure ({x : PParabolic.Space n | ‖x-y‖ < 16*r}) ×ˢ
            Icc (e - KD*ω^(2-p.val)*r^p.val) e ⊆ U →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ‖x-y‖ < 16*r} ×ˢ Ioo (e - KD*ω^(2-p.val)*r^p.val) e),
          m ≤ u z ∧ u z ≤ m+ω) →
        ∃ m' : ℝ,
          ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ‖x-y‖ < 2*r} ×ˢ Ioo (e - β*(KD*ω^(2-p.val)*r^p.val)) e),
            m' ≤ u z ∧ u z ≤ m' + θ*ω) ∧
      (∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ u : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSolution p U u →
        ∀ (y : PParabolic.Space n) (e m r ω : ℝ), 0 < r → 0 < ω →
        closure ({x : PParabolic.Space n | ‖x-y‖ < 16*r}) ×ˢ
            Icc (e - KD*ω^(2-p.val)*r^p.val) e ⊆ U →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ‖x-y‖ < 16*r} ×ˢ Ioo (e - KD*ω^(2-p.val)*r^p.val) e),
          u z = m) →
        ∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ‖x-y‖ < 2*r} ×ˢ Ioo (e - β*(KD*ω^(2-p.val)*r^p.val)) e),
          u z = m))) ∧
      ((0 < σ ∧ σ < (1/(2*Real.sqrt (n : ℝ)))/4 ∧ 8*σ < 1 ∧
      θ^(2-p.val)*σ^p.val < min β (1/2 : ℝ) ∧
      q = p.val + (2-p.val)*Real.log θ/Real.log σ ∧ 1 < q ∧
      K = KD*(1/(2*Real.sqrt (n : ℝ)))^p.val ∧
      (∀ (R0 ω0 top : ℝ) (y : PParabolic.Space n), 0 < R0 → 0 < ω0 →
        let Rj : ℕ → ℝ := fun j => σ^j*R0
        let ωj : ℕ → ℝ := fun j => θ^j*ω0
        let Hj : ℕ → ℝ := fun j => K*(ωj j)^(2-p.val)*(Rj j)^p.val
        (∀ j : ℕ,
          Hj j = Hj 0*(θ^(2-p.val)*σ^p.val)^j ∧
          Hj j = Hj 0*σ^((j : ℝ)*q)) ∧
        (∀ j : ℕ,
          closure {x : PParabolic.Space n |
            ‖x-y‖ < 16*(1/(2*Real.sqrt (n : ℝ)))*(Rj j)} ×ˢ
              Icc (top-Hj j) top ⊆
          closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj j)} ×ˢ
              Icc (top-Hj j) top) ∧
        (∀ j : ℕ,
          {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj (j+1))} ×ˢ
              Icc (top-Hj (j+1)) top ⊆
          {x : PParabolic.Space n | ‖x-y‖ < 2*(1/(2*Real.sqrt (n : ℝ)))*(Rj j)} ×ˢ
              Icc (top-β*(Hj j)) top)))) ∧
      ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ u : PParabolic.Space n × ℝ → ℝ,
        ∀ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G →
        ∀ (y : PParabolic.Space n) (e R ω m : ℝ), 0 < R → 0 < ω →
        let c : ℝ := 1/(2*Real.sqrt (n : ℝ))
        let H : ℝ := K*ω^(2-p.val)*R^p.val
        let Hnext : ℝ := K*(θ*ω)^(2-p.val)*(σ*R)^p.val
        let Rj : ℕ → ℝ := fun j => σ^j*R
        let ωj : ℕ → ℝ := fun j => θ^j*ω
        let Hj : ℕ → ℝ := fun j => K*(ωj j)^(2-p.val)*(Rj j)^p.val
        (closure {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R} ×ˢ Icc (e-H) e ⊆ U) →
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*R} ×ˢ Ioo (e-H) e),
          m ≤ u z ∧ u z ≤ m+ω) →
        ((closure ({x : PParabolic.Space n | ‖x-y‖ < 16*c*R}) ×ˢ Icc (e-H) e ⊆ U) ∧
        (∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ‖x-y‖ < 16*c*R} ×ˢ Ioo (e-H) e),
          m ≤ u z ∧ u z ≤ m+ω) ∧
        Hnext < β*H ∧
        ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(σ*R)} ×ˢ Ioo (e-Hnext) e ⊆
          {x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ×ˢ Ioo (e-β*H) e) ∧
        ∃ m' : ℝ,
          (m'+θ*ω)-m' = θ*ω ∧
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ‖x-y‖ < 2*c*R} ×ˢ Ioo (e-β*H) e),
            m' ≤ u z ∧ u z ≤ m'+θ*ω) ∧
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(σ*R)} ×ˢ Ioo (e-Hnext) e),
            m' ≤ u z ∧ u z ≤ m'+θ*ω)) ∧
        (∃ mseq : ℕ → ℝ,
          mseq 0 = m ∧
          (∀ j : ℕ, (mseq (j+1)+θ*ωj j)-mseq (j+1) = θ*ωj j) ∧
          ∃ N : Set (PParabolic.Space n × ℝ), volume N = 0 ∧
            ∀ z, z ∉ N → ∀ j : ℕ,
              (z ∈ ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj j)} ×ˢ Ioo (e-Hj j) e) →
                mseq j ≤ u z ∧ u z ≤ mseq j+ωj j) ∧
              (z ∈ ({x : PParabolic.Space n | ‖x-y‖ < 16*c*(Rj j)} ×ˢ Ioo (e-Hj j) e) →
                mseq j ≤ u z ∧ u z ≤ mseq j+ωj j) ∧
              (z ∈ ({x : PParabolic.Space n | ‖x-y‖ < 2*c*(Rj j)} ×ˢ Ioo (e-β*(Hj j)) e) →
                mseq (j+1) ≤ u z ∧ u z ≤ mseq (j+1)+θ*ωj j) ∧
              (z ∈ ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 8*(Rj (j+1))} ×ˢ Ioo (e-Hj (j+1)) e) →
                mseq (j+1) ≤ u z ∧ u z ≤ mseq (j+1)+θ*ωj j))  := by
  exact Wiener.Resolutivity.Regularity.iteration_step_from_geometry p _hn


end Wiener.Resolutivity.Regularity
