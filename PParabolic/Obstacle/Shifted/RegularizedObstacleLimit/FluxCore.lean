/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
public import PParabolic.Analysis.Monotone.VectorSuperposition
public import PParabolic.Existence.Rothe.Legacy.CappedPenaltyReaction.PenaltyDualProperties
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PParabolic.Equation.Operator.VectorMinty
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
public import PParabolic.Equation.Operator.MintyIdentification
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private theorem c14RN168Core_energyPairEvent {n : ℕ} {p : PParabolic.Exponent}
    {μ : Measure (PParabolic.Space n × ℝ)}
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (gradSeq : ℕ → Lp (PParabolic.HilbertVec n) p.q μ)
    (grad : Lp (PParabolic.HilbertVec n) p.q μ)
    (hEnergyLimsup : Filter.limsup
      (fun k => ((∫ y, inner ℝ (xiSeq k y)
        (gradSeq k y - grad y) ∂μ : ℝ) : EReal)) atTop ≤ 0) :
    ∀ e : ℝ, 0 < e → ∀ᶠ k in atTop,
      PParabolic.Analysis.Internal.fluxLpPairing p (xiSeq k) (gradSeq k - grad) < e := by
  intro e he
  have hl := (Filter.limsup_le_iff).1 hEnergyLimsup
  have heE : (0 : EReal) < (e : EReal) := EReal.coe_lt_coe_iff.mpr he
  have hle := hl e heE
  filter_upwards [hle] with k hk
  have hformula := PParabolic.Analysis.Internal.fluxLpPairing_apply p (xiSeq k)
    (gradSeq k - grad)
  have hsub : (fun y => inner ℝ (xiSeq k y) ((gradSeq k - grad) y)) =ᵐ[μ]
      fun y => inner ℝ (xiSeq k y) (gradSeq k y - grad y) := by
    filter_upwards [Lp.coeFn_sub (gradSeq k) grad] with y hy
    exact congrArg (inner ℝ (xiSeq k y)) hy
  have hreal : (∫ y, inner ℝ (xiSeq k y) (gradSeq k y - grad y) ∂μ) < e :=
    EReal.coe_lt_coe_iff.mp hk
  rw [hformula, integral_congr_ae hsub]
  exact hreal

private theorem c14RN168Core_nemytskiiPairIntegral {n : ℕ} {p : PParabolic.Exponent}
    {μ : Measure (PParabolic.Space n × ℝ)}
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (N : Lp (PParabolic.HilbertVec n) p.q μ → Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hN : ∀ z, N z =ᵐ[μ] fun y => G y (z y))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (u : Lp (PParabolic.HilbertVec n) p.q μ)
    (hxi : xi = N u) :
    (∫ y, inner ℝ (G y (u y)) (u y) ∂μ) =
      PParabolic.Analysis.Internal.fluxLpPairing p xi u := by
  have hAE : (fun y => inner ℝ (G y (u y)) (u y)) =ᵐ[μ]
      fun y => inner ℝ (N u y) (u y) := by
    filter_upwards [hN u] with y hy
    exact congrArg (fun z => inner ℝ z (u y)) hy.symm
  calc
    _ = ∫ y, inner ℝ (N u y) (u y) ∂μ := integral_congr_ae hAE
    _ = PParabolic.Analysis.Internal.fluxLpPairing p (N u) u :=
      (PParabolic.Analysis.Internal.fluxLpPairing_apply p (N u) u).symm
    _ = PParabolic.Analysis.Internal.fluxLpPairing p xi u :=
      congrArg (fun z => PParabolic.Analysis.Internal.fluxLpPairing p z u) hxi.symm

private theorem c14RN168Core_diagonalEvent
    (a b diagonal : ℕ → ℝ) (limit : ℝ)
    (ha : ∀ e : ℝ, 0 < e → ∀ᶠ k in atTop, a k < e)
    (hb : ∀ e : ℝ, 0 < e → ∀ᶠ k in atTop, b k < limit + e)
    (hidentity : ∀ k, diagonal k = a k + b k) :
    ∀ e : ℝ, 0 < e → ∀ᶠ k in atTop, diagonal k ≤ limit + e := by
  intro e he
  have hae := ha (e / 2) (by linarith)
  have hbe := hb (e / 2) (by linarith)
  filter_upwards [hae, hbe] with k hak hbk
  rw [hidentity k]
  linarith

/-- A Minty pairing lemma for the selected subsequence. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14_flux_identification {n : ℕ} {p : PParabolic.Exponent}
    {μ : Measure (PParabolic.Space n × ℝ)}
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (uSeq : ℕ → Lp (PParabolic.HilbertVec n) p.q μ)
    (u : Lp (PParabolic.HilbertVec n) p.q μ)
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hm : ∀ z, AEStronglyMeasurable (fun y => G y z) μ)
    (hc : ∀ᵐ y ∂μ, Continuous (G y))
    (g : PParabolic.Space n × ℝ → ℝ) (hg : MemLp g p.dual.q μ)
    (C : ℝ)
    (hGrowth : ∀ᵐ y ∂μ, ∀ z,
      ‖G y z‖ ≤ C * (g y + ‖z‖ ^ (p.val - 1)))
    (hXiSeq : ∀ k, xiSeq k =
      PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hGrowth (uSeq k))
    (hMono : ∀ᵐ y ∂μ, ∀ z w,
      0 ≤ inner ℝ (G y z - G y w) (z - w))
    (hWeakGrad : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ),
      Tendsto (fun k => L (uSeq k)) atTop (𝓝 (L u)))
    (hWeakFlux : ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q μ),
      Tendsto (fun k => L
        (PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hGrowth (uSeq k)))
        atTop (𝓝 (L xi)))
    (hEnergyLimsup : Filter.limsup
      (fun k => ((∫ y, inner ℝ (xiSeq k y)
        (uSeq k y - u y) ∂μ : ℝ) : EReal)) atTop ≤ 0) :
    xi =ᵐ[μ] fun y => G y (u y) := by
  let N := PParabolic.Analysis.Internal.vectorNemytskii p G hm hc g hg C hGrowth
  have hN (z : Lp (PParabolic.HilbertVec n) p.q μ) :
      N z =ᵐ[μ] fun y => G y (z y) :=
    PParabolic.Analysis.Internal.coeFn_vectorNemytskii p G hm hc g hg C hGrowth z
  let B : Lp (PParabolic.HilbertVec n) p.dual.q μ →L[ℝ]
      StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q μ) := PParabolic.Analysis.Internal.fluxLpPairing p
  have hPair : Tendsto (fun k => B (xiSeq k) u) atTop
      (𝓝 (B xi u)) := by
    exact (hWeakFlux (B.flip u)).congr'
      (Filter.Eventually.of_forall fun k =>
        congrArg (B.flip u) (hXiSeq k).symm)
  have hAEvent : ∀ e : ℝ, 0 < e →
      ∀ᶠ k in atTop, B (xiSeq k) (uSeq k - u) < e := by
    simpa only [B] using Wiener.Resolutivity.Obstacle.c14RN168Core_energyPairEvent xiSeq uSeq u hEnergyLimsup
  have hBEvent : ∀ e : ℝ, 0 < e →
      ∀ᶠ k in atTop, B (xiSeq k) u < B xi u + e := by
    intro e he
    exact hPair.eventually (Iio_mem_nhds (by linarith))
  let diagonal : ℕ → ℝ := fun k =>
    ∫ y, inner ℝ (G y (uSeq k y)) (uSeq k y) ∂μ
  let aPair : ℕ → ℝ := fun k => B (xiSeq k) (uSeq k - u)
  let bPair : ℕ → ℝ := fun k => B (xiSeq k) u
  have hDiagonalIdentity (k : ℕ) : diagonal k = aPair k + bPair k := by
    have hNidentity := Wiener.Resolutivity.Obstacle.c14RN168Core_nemytskiiPairIntegral G N hN
      (xiSeq k) (uSeq k) (hXiSeq k)
    have hdecomp : B (xiSeq k) (uSeq k) =
        B (xiSeq k) (uSeq k - u) + B (xiSeq k) u := by
      have h := (B (xiSeq k)).map_sub (uSeq k) u
      linarith
    change (∫ y, inner ℝ (G y (uSeq k y)) (uSeq k y) ∂μ) = _
    rw [hNidentity, hdecomp]
  have hdiag' := Wiener.Resolutivity.Obstacle.c14RN168Core_diagonalEvent aPair bPair diagonal
    (B xi u) hAEvent
    (fun e he => by
      have h := hBEvent e he
      have hlimit := PParabolic.Analysis.Internal.fluxLpPairing_apply p xi u
      simpa only [B, hlimit] using h)
    hDiagonalIdentity
  have hdiag : ∀ e : ℝ, 0 < e → ∀ᶠ k in atTop,
      (∫ y, inner ℝ (G y (uSeq k y)) (uSeq k y) ∂μ) ≤
        (∫ y, inner ℝ (xi y) (u y) ∂μ) + e := by
    intro e he
    have h := hdiag' e he
    have h' : ∀ᶠ k in atTop,
        diagonal k ≤ PParabolic.Analysis.Internal.fluxLpPairing p xi u + e := by
      simpa only [B] using h
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply p xi u] at h'
    simpa only [diagonal] using h'
  exact (PParabolic.Equation.Internal.vector_minty_identification p G hm hc g hg C hGrowth hMono
    uSeq u xi hWeakGrad hWeakFlux hdiag).2.2


local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c14RN168CoreXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

private theorem c14RN168_retainEquationGeneric
    {α β Test : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (timeTerm : Test → β → ℝ)
    (sourceTerm : Test → α → ℝ)
    (limitTerm : Test → α → ℝ)
    (rhs : Test → ℝ)
    (hEquation : ∀ v, (∫ t, timeTerm v t ∂ν) +
      ∫ y, sourceTerm v y ∂μ = rhs v)
    (hPair : ∀ v, sourceTerm v =ᵐ[μ] limitTerm v) :
    ∀ v, (∫ t, timeTerm v t ∂ν) + ∫ y, limitTerm v y ∂μ = rhs v := by
  intro v
  calc
    (∫ t, timeTerm v t ∂ν) + ∫ y, limitTerm v y ∂μ =
        (∫ t, timeTerm v t ∂ν) + ∫ y, sourceTerm v y ∂μ := by
      congr 1
      exact (integral_congr_ae (hPair v)).symm
    _ = rhs v := hEquation v

private theorem c14_step1_equation_bundle {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (P : d.X →L[ℝ] Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gm : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (u : d.X) (du : d.XStar)
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (mu : Lp ℝ ∞ (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n → PParabolic.HilbertVec n)
    (hflux : xi =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => G y (Gm u y))
    (hEquation : ∀ v : d.X,
      (∫ t, du.1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (xi y) (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    (xi =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => G y (Gm u y)) ∧
    (∀ v : d.X,
      (∫ t, du.1 t (v.1 t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (G y (Gm u y)) (Gm v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
      ∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
  have hpair (v : d.X) :
      (fun y => inner ℝ (xi y) (Gm v y)) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
        fun y => inner ℝ (G y (Gm u y)) (Gm v y) := by
    filter_upwards [hflux] with y hy
    exact congrArg (fun z => inner ℝ z (Gm v y)) hy
  exact ⟨hflux, c14RN168_retainEquationGeneric
    (fun v t => du.1 t (v.1 t))
    (fun v y => inner ℝ (xi y) (Gm v y))
    (fun v y => inner ℝ (G y (Gm u y)) (Gm v y))
    (fun v => ∫ y, (d.q y + mu y) * P v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
    hEquation hpair⟩

end Wiener.Resolutivity.Obstacle
end
