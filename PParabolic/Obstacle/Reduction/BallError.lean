/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Supersolutions.Classes
import PParabolic.Obstacle.Reduction.ClippedMajorant
import PParabolic.Obstacle.Reduction.MajorantPasting
import PParabolic.Supersolutions.Majorants

/-! Approximation of whole-space raw reductions by finite ball references. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set

namespace PParabolic.Supersolutions.Comparison

/-- one collar radius works for every matching ball continuation. The whole-space raw reduction is
at most the real representative of the ball raw reduction plus the prescribed tolerance, at
every point of the full continuation. -/
theorem raw_reduction_le_finite_reference_add_error {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (hp₂ : p.val < 2) (K : Set (PParabolic.Space n × ℝ))
    (hK : IsCompact K) (a : ℝ) (ha : 0 < a) (b₀ : ℝ)
    (hb₀ : ∀ y ∈ K, b₀ < y.2) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Rδ : ℝ, 0 < Rδ ∧
      ∀ (R b : ℝ), Rδ ≤ R → b ≤ b₀ →
        let G : Set (PParabolic.Space n × ℝ) :=
          PParabolic.euclideanBall R ×ˢ Set.Ioi b
        K ⊆ G →
        ∀ z : G,
          PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ
              (K.indicator fun _ => a) z.val ≤
            ((PParabolic.Supersolutions.Comparison.pointwiseReduction p G
                (K.indicator fun _ => a) z.val).toReal + δ : ℝ) := by
  classical
  obtain ⟨H, Rδ, hHsuper, hHbounds, hHK, hRδ, hSmall, hPaste⟩ :=
    PParabolic.Supersolutions.Comparison.exists_pasted_pointwiseMajorant
      hn p hp hp₂ K hK a ha b₀ hb₀ δ hδ
  refine ⟨Rδ, hRδ, ?_⟩
  intro R b hR hbottom G hKG z
  let ψ : PParabolic.Space n × ℝ → ℝ := K.indicator fun _ => a
  have hGopen : IsOpen G :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hzG : z.val ∈ G := z.property
  have hObstacle :
      ψ = fun y => a * Set.indicator K (fun _ => (1 : ℝ)) y := by
    funext y
    by_cases hy : y ∈ K <;> simp [ψ, hy]
  have hBounds :=
    PParabolic.Supersolutions.Comparison.pointwiseReduction_indicator_bounds
      p G hGopen K hK hKG a ha
  have hRawGnonneg :
      (0 : EReal) ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction
        p G ψ z.val := by
    simpa only [hObstacle] using (hBounds.2 z.val hzG).1
  have hRawGle :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p G ψ z.val ≤
        (a : EReal) := by
    simpa only [hObstacle] using (hBounds.2 z.val hzG).2
  have hRawGcoe :
      ((PParabolic.Supersolutions.Comparison.pointwiseReduction p G ψ z.val).toReal : EReal) =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p G ψ z.val :=
    EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top a) hRawGle)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le hRawGnonneg))
  have hGlobalRaw :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ ψ z.val -
          (δ : EReal) ≤
        PParabolic.Supersolutions.Comparison.pointwiseReduction p G ψ z.val := by
    change PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ ψ z.val -
        (δ : EReal) ≤
      ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p G ψ, v.val z.val
    apply le_iInf
    intro v
    have hvPaste : v.val ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p G
          (fun y => a * Set.indicator K (fun _ => (1 : ℝ)) y) := by
      simpa only [hObstacle] using v.property
    obtain ⟨_hmMajorant, hmProperties, _hmShiftSuper⟩ :=
      PParabolic.Supersolutions.Comparison.clipped_shifted_majorant
        p G hGopen K hK hKG a ha v.val hvPaste δ hδ
    obtain ⟨_hOn, _hOff, hFPasteMajorant, hFleW⟩ :=
      hPaste R b hR hbottom hKG v.val hvPaste
    let F : PParabolic.Space n × ℝ → EReal :=
      PParabolic.Dirichlet.Internal.Comparison.pastedMinimum G H
        (fun y => (((min (v.val y) (a : EReal)).toReal + δ : ℝ) : EReal))
    have hFmajorant : F ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Set.univ ψ := by
      simpa only [hObstacle, F] using hFPasteMajorant
    have hGlobalLeF :
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ ψ z.val ≤ F z.val := by
      change (⨅ u : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Set.univ ψ,
        u.val z.val) ≤ F z.val
      exact iInf_le_of_le ⟨F, hFmajorant⟩ le_rfl
    have hMinCoe :
        ((min (v.val z.val) (a : EReal)).toReal : EReal) =
          min (v.val z.val) (a : EReal) := (hmProperties z.val hzG).2.2.1
    have hGlobalLeMadd :
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ ψ z.val ≤
          min (v.val z.val) (a : EReal) + (δ : EReal) := by
      calc
        _ ≤ F z.val := hGlobalLeF
        _ ≤ (((min (v.val z.val) (a : EReal)).toReal + δ : ℝ) : EReal) := by
          exact hFleW z.val hzG
        _ = min (v.val z.val) (a : EReal) + (δ : EReal) := by
          simp only [EReal.coe_add, hMinCoe]
    have hGlobalLeMinSub :
        PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ ψ z.val -
          (δ : EReal) ≤ min (v.val z.val) (a : EReal) :=
      (EReal.sub_le_iff_le_add
        (Or.inl (EReal.coe_ne_bot δ))
        (Or.inl (EReal.coe_ne_top δ))).2 hGlobalLeMadd
    exact hGlobalLeMinSub.trans (min_le_left _ _)
  have hRestored :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ ψ z.val ≤
        PParabolic.Supersolutions.Comparison.pointwiseReduction p G ψ z.val +
          (δ : EReal) :=
    (EReal.sub_le_iff_le_add
      (Or.inl (EReal.coe_ne_bot δ))
      (Or.inl (EReal.coe_ne_top δ))).mp hGlobalRaw
  change PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ ψ z.val ≤
    ((PParabolic.Supersolutions.Comparison.pointwiseReduction p G ψ z.val).toReal + δ : ℝ)
  calc
    PParabolic.Supersolutions.Comparison.pointwiseReduction p Set.univ ψ z.val ≤
        PParabolic.Supersolutions.Comparison.pointwiseReduction p G ψ z.val +
          (δ : EReal) := hRestored
    _ = ((PParabolic.Supersolutions.Comparison.pointwiseReduction p G ψ z.val).toReal + δ : ℝ) := by
      calc
        _ = ((PParabolic.Supersolutions.Comparison.pointwiseReduction p G ψ z.val).toReal : EReal) +
              (δ : EReal) := congrArg (fun x : EReal => x + (δ : EReal)) hRawGcoe.symm
        _ = ((PParabolic.Supersolutions.Comparison.pointwiseReduction p G ψ z.val).toReal + δ : ℝ) :=
          (EReal.coe_add _ _).symm

end PParabolic.Supersolutions.Comparison
