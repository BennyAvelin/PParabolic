/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolSelected
import PParabolic.Obstacle.Shifted.PenaltyProductEnergy.EndpointLowerSemicontinuity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section

open MeasureTheory Filter Wiener
open scoped ENNReal Topology

noncomputable section

namespace Wiener.Resolutivity.Obstacle

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC9Module

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219DualModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.XStar :=
  @NormedSpace.toModule ℝ d.XStar (inferInstance : NormedField ℝ)
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11XStarNormedAddCommGroup d).toSeminormedAddCommGroup
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11XStarNormedSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219gXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    Module ℝ d.X :=
  @NormedSpace.toModule ℝ d.X (inferInstance : NormedField ℝ)
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed d).toSeminormedAddCommGroup (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d)

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219SpatialFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
  isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219TimeFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
  isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

local instance _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataRN219ProductFinite {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance

/-- Convert the complete tested-equation limit selected-sequence output to the regular-solution constructor
input, retaining the very same reaction witness and the EReal limsup. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC12Body {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (epsilon : ℕ → ℝ)
    (h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  (((h₁ : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) ∧
    (∀ k, (g k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => lim.muSeq k y * (maps.P (lim.uSeq k) y - d.psiExtension y)) ∧
    (∀ k, ‖g k‖ ≤ epsilon (lim.subseq k) * ‖h₁‖) ∧
    Tendsto (fun k => epsilon (lim.subseq k) * ‖h₁‖) atTop (𝓝 0) ∧
    Tendsto (fun k => ‖g k‖) atTop (𝓝 0)) ∧
    Filter.limsup (fun k => ∫ y, inner ℝ (lim.xiSeq k y)
      (maps.G (lim.uSeq k) y - maps.G lim.u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop ≤ 0)


def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolConstructorC11Input {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (ULimit : ℝ → d.H) : Prop :=
  PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC11Body d maps lim ULimit

attribute [local irreducible] PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolConstructorC11Input

/-- The five conclusions supplied to the regular-solution constructor at the same fixed
tested-equation limit witness. -/
def _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolConstructorC12Conclusion {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (epsilon : ℕ → ℝ)
    (g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) : Prop :=
  (∀ k, g k =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => lim.muSeq k y * (maps.P (lim.uSeq k) y - d.psiExtension y)) ∧
  (∀ k, ‖g k‖ ≤ epsilon (lim.subseq k) *
      ENNReal.toReal (eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) ∧
  Tendsto (fun k => epsilon (lim.subseq k) *
      ENNReal.toReal (eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)))
      atTop (𝓝 0) ∧
  Tendsto (fun k => ‖g k‖) atTop (𝓝 0) ∧
  Filter.limsup (fun k => ((∫ y, inner ℝ (lim.xiSeq k y)
      (maps.G (lim.uSeq k) y - maps.G lim.u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d : ℝ) : EReal))
      atTop ≤ 0

private theorem c14RN219_C12_residual {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (epsilon : ℕ → ℝ)
    (h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC12Body d maps lim epsilon h₁ g) :
    (h₁ : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d y) 0) := h.1.1

private theorem c14RN219_C12_reaction {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (epsilon : ℕ → ℝ)
    (h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC12Body d maps lim epsilon h₁ g) :
    ∀ k, (g k : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      fun y => lim.muSeq k y * (maps.P (lim.uSeq k) y - d.psiExtension y) := h.1.2.1

private theorem c14RN219_C12_norm_bound {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (epsilon : ℕ → ℝ)
    (h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC12Body d maps lim epsilon h₁ g) :
    ∀ k, ‖g k‖ ≤ epsilon (lim.subseq k) * ‖h₁‖ := h.1.2.2.1

private theorem c14RN219_C12_epsilon_tendsto {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (epsilon : ℕ → ℝ)
    (h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC12Body d maps lim epsilon h₁ g) :
    Tendsto (fun k => epsilon (lim.subseq k) * ‖h₁‖) atTop (𝓝 0) :=
  h.1.2.2.2.1

private theorem c14RN219_C12_g_tendsto {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (epsilon : ℕ → ℝ)
    (h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC12Body d maps lim epsilon h₁ g) :
    Tendsto (fun k => ‖g k‖) atTop (𝓝 0) := h.1.2.2.2.2

private theorem c14RN219_C12_real_limsup {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (epsilon : ℕ → ℝ)
    (h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (h : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC12Body d maps lim epsilon h₁ g) :
    Filter.limsup (fun k => ∫ y, inner ℝ (lim.xiSeq k y)
      (maps.G (lim.uSeq k) y - maps.G lim.u y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) atTop ≤ 0 := h.2

private theorem c14RN219_selected_weak_sequences {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (ULimit : ℝ → d.H)
    (hC11 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolConstructorC11Input d maps lim ULimit) :
    (∀ L : StrongDual ℝ d.X,
      Tendsto (fun k => L (lim.uSeq k)) atTop (𝓝 (L lim.u))) ∧
    (∀ L : StrongDual ℝ
        (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun k => L (lim.xiSeq k)) atTop (𝓝 (L lim.xi))) := by
  constructor
  · intro L
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolConstructorC11Input PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC11Body at hC11
    rcases hC11 with ⟨_, hWeakU, _, _, _, _, _, _, _, _, _, _, _⟩
    simpa only [lim.selected_u] using hWeakU L
  · intro L
    unfold PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolConstructorC11Input PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC11Body at hC11
    rcases hC11 with ⟨_, _, _, hWeakXi, _, _, _, _, _, _, _, _, _⟩
    have hxiEq (k : ℕ) : lim.xiSeq k = lim.xiSource (lim.subseq k) := by
      apply Lp.ext
      exact lim.selected_xi k
    exact (hWeakXi L).congr' (Filter.Eventually.of_forall fun k =>
      congrArg L (hxiEq k).symm)

private theorem c14RN219_flux_integral_norm_bounded {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p)
    (G : d.X →L[ℝ] Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (uSeq : ℕ → d.X) (u₀ : d.X)
    (xiSeq : ℕ → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (xi : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hWeakU : ∀ L : StrongDual ℝ d.X,
      Tendsto (fun k => L (uSeq k)) atTop (𝓝 (L u₀)))
    (hWeakXi : ∀ L : StrongDual ℝ
        (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun k => L (xiSeq k)) atTop (𝓝 (L xi))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, ‖∫ y, inner ℝ (xiSeq k y)
      (G (uSeq k) y - G u₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d‖ ≤ B := by
  let Y := Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)
  have hWeakG : ∀ L : StrongDual ℝ Y,
      Tendsto (fun k => L (G (uSeq k))) atTop (𝓝 (L (G u₀))) := by
    intro L
    exact hWeakU (L.comp G)
  have hGbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖G (uSeq k)‖ ≤ C :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_weak_sequence_bounded (X := Y)
      (u := fun k => G (uSeq k)) (u₀ := G u₀) hWeakG
  have hXibound : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖xiSeq k‖ ≤ C :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C12_step2_weak_sequence_bounded
      (X := Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      (u := xiSeq) (u₀ := xi) hWeakXi
  obtain ⟨Cg, hCg, hGk⟩ := hGbound
  obtain ⟨Cxi, hCxi, hxiBound⟩ := hXibound
  have hGradBound (k : ℕ) :
      ‖G (uSeq k - u₀)‖ ≤ Cg + ‖G u₀‖ := by
    calc
      ‖G (uSeq k - u₀)‖ = ‖G (uSeq k) - G u₀‖ := by
        exact congrArg norm (map_sub G (uSeq k) u₀)
      _ ≤ ‖G (uSeq k)‖ + ‖G u₀‖ := norm_sub_le _ _
      _ ≤ Cg + ‖G u₀‖ := add_le_add (hGk k) le_rfl
  let F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →L[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) →L[ℝ] ℝ :=
    PParabolic.Analysis.Internal.fluxLpPairing p
  let B : ℝ := (‖F‖ * Cxi) * (Cg + ‖G u₀‖)
  have hBNonneg : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg (norm_nonneg F) hCxi)
      (add_nonneg hCg (norm_nonneg _))
  refine ⟨B, hBNonneg, ?_⟩
  intro k
  have hPair : (∫ y, inner ℝ (xiSeq k y)
      (G (uSeq k) y - G u₀ y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      F (xiSeq k) (G (uSeq k - u₀)) := by
    calc
      _ = ∫ y, inner ℝ (xiSeq k y) (G (uSeq k - u₀) y)
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
        apply integral_congr_ae
        have hGsub : (G (uSeq k - u₀) :
            Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) =
            G (uSeq k) - G u₀ := G.map_sub _ _
        have hGae : (fun y => G (uSeq k) y - G u₀ y) =ᵐ[
            PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] fun y => G (uSeq k - u₀) y :=
          ((Lp.ext_iff.mp hGsub).trans
            (Lp.coeFn_sub (G (uSeq k)) (G u₀))).symm
        filter_upwards [hGae] with y hy
        exact congrArg (inner ℝ (xiSeq k y)) hy
      _ = F (xiSeq k) (G (uSeq k - u₀)) :=
        (PParabolic.Analysis.Internal.fluxLpPairing_apply p _ _).symm
  have hFxi : ‖F (xiSeq k)‖ ≤ ‖F‖ * Cxi :=
    (F.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hxiBound k) (norm_nonneg _))
  rw [hPair]
  change ‖F (xiSeq k) (G (uSeq k - u₀))‖ ≤
    (‖F‖ * Cxi) * (Cg + ‖G u₀‖)
  calc
    ‖F (xiSeq k) (G (uSeq k - u₀))‖ ≤
        ‖F (xiSeq k)‖ * ‖G (uSeq k - u₀)‖ :=
      (F (xiSeq k)).le_opNorm _
    _ ≤ (‖F‖ * Cxi) * (Cg + ‖G u₀‖) :=
      mul_le_mul hFxi (hGradBound k) (norm_nonneg _) (mul_nonneg (norm_nonneg F) hCxi)

private theorem c14RN219_ereal_limsup_of_bounded_real {f : ℕ → ℝ} {B : ℝ}
    (_hB : 0 ≤ B) (hBound : ∀ k, ‖f k‖ ≤ B)
    (hLimsup : Filter.limsup f atTop ≤ 0) :
    Filter.limsup (fun k => (f k : EReal)) atTop ≤ 0 := by
  have hRealBound : atTop.IsBoundedUnder (· ≤ ·) f :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun k =>
      (le_trans (le_abs_self _) (hBound k)))
  have hRealCobound : atTop.IsCoboundedUnder (· ≤ ·) f :=
    isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun k => neg_le_of_abs_le (hBound k))
  let FE : ℕ → EReal := fun k => (f k : EReal)
  have hERealBound : atTop.IsBoundedUnder (· ≤ ·) FE :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun k =>
      EReal.coe_le_coe_iff.mpr (le_trans (le_abs_self _) (hBound k)))
  have hERealCobound : atTop.IsCoboundedUnder (· ≤ ·) FE :=
    isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun k => EReal.coe_le_coe_iff.mpr
        (neg_le_of_abs_le (hBound k)))
  have hRealUpper (r : ℝ) (hr : 0 < r) : ∀ᶠ k in atTop, f k < r :=
    (Filter.limsup_le_iff hRealCobound hRealBound).1 hLimsup r hr
  have hERealUpper (y : EReal) (hy : (0 : EReal) < y) :
      ∀ᶠ k in atTop, FE k ≤ y := by
    cases y with
    | bot => simp at hy
    | top => exact Eventually.of_forall fun _ => le_top
    | coe r =>
      have hr : 0 < r := EReal.coe_lt_coe_iff.mp hy
      exact (hRealUpper r hr).mono fun k hk => EReal.coe_le_coe_iff.mpr hk.le
  have hERealLimsup : Filter.limsup FE atTop ≤ (0 : EReal) :=
    (Filter.limsup_le_iff' hERealCobound hERealBound).2 hERealUpper
  simpa only [FE] using hERealLimsup

theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_c12_selected_input {n : ℕ} {p : PParabolic.Exponent}
    (d : PParabolic.ShiftedObstacleData n p) (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (lim : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolC11Limits d) (ULimit : ℝ → d.H)
    (epsilon : ℕ → ℝ)
    (h₁ : Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (g : ℕ → Lp ℝ 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hC11 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolConstructorC11Input d maps lim ULimit)
    (hC12 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolSelectedC12Body d maps lim epsilon h₁ g) :
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolConstructorC12Conclusion d maps lim epsilon g := by
  have hResidual := Wiener.Resolutivity.Obstacle.c14RN219_C12_residual d maps lim epsilon h₁ g hC12
  have hReaction := Wiener.Resolutivity.Obstacle.c14RN219_C12_reaction d maps lim epsilon h₁ g hC12
  have hBound := Wiener.Resolutivity.Obstacle.c14RN219_C12_norm_bound d maps lim epsilon h₁ g hC12
  have hEpsilon := Wiener.Resolutivity.Obstacle.c14RN219_C12_epsilon_tendsto d maps lim epsilon h₁ g hC12
  have hG := Wiener.Resolutivity.Obstacle.c14RN219_C12_g_tendsto d maps lim epsilon h₁ g hC12
  have hRealLimsup := Wiener.Resolutivity.Obstacle.c14RN219_C12_real_limsup d maps lim epsilon h₁ g hC12
  have hCoeffAE : (h₁ : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d := by
    filter_upwards [hResidual] with y hy
    simpa only [PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerResidual] using hy
  have hCoeffMem : MemLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) 1 (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient_memLp d).mono_exponent (by norm_num)
  let coeffLp := hCoeffMem.toLp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)
  have hLpEq : h₁ = coeffLp := by
    apply Lp.ext
    filter_upwards [hCoeffAE, hCoeffMem.coeFn_toLp] with y hy₁ hy₂
    exact hy₁.trans hy₂.symm
  have hNorm : ‖h₁‖ =
      ENNReal.toReal (eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) 1
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) := by
    calc
      ‖h₁‖ = ‖coeffLp‖ := congrArg norm hLpEq
      _ = ENNReal.toReal (eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) 1
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) := Lp.norm_toLp _ _
  have hEpsilon : Tendsto (fun k => epsilon (lim.subseq k) *
      ENNReal.toReal (eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) 1
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) atTop (𝓝 0) := by
    have hEq : (fun k => epsilon (lim.subseq k) *
        ENNReal.toReal (eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) 1
          (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))) = fun k => epsilon (lim.subseq k) * ‖h₁‖ := by
      funext k
      rw [hNorm]
    rw [hEq]
    exact hEpsilon
  have hBound' : ∀ k, ‖g k‖ ≤ epsilon (lim.subseq k) *
      ENNReal.toReal (eLpNorm (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d) 1
        (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) := by
    intro k
    simpa only [hNorm] using hBound k

  have hWeak := Wiener.Resolutivity.Obstacle.c14RN219_selected_weak_sequences d maps lim ULimit hC11
  obtain ⟨B, hBNonneg, hFluxBound⟩ :=
    Wiener.Resolutivity.Obstacle.c14RN219_flux_integral_norm_bounded d maps.G lim.uSeq lim.u
      lim.xiSeq lim.xi hWeak.1 hWeak.2
  refine ⟨hReaction, hBound', hEpsilon, hG, ?_⟩
  exact Wiener.Resolutivity.Obstacle.c14RN219_ereal_limsup_of_bounded_real hBNonneg hFluxBound hRealLimsup

end Wiener.Resolutivity.Obstacle
end
