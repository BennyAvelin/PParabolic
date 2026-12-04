/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Dirichlet.BoxUnion.UseEllipticZeroExtension
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison
open scoped Topology ENNReal
namespace Wiener.Resolutivity.Dirichlet

/-- The source zero-extension supersolution and its actual continuous `L²` time path.
The zero branch records the smaller-ball essential-supremum estimate used in the
boundary-decay step. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dc24_truncation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (x0 : PParabolic.Space n) (hx : x0 ∈ frontier D) (r0 F ν : ℝ)
    (hr0 : 0 < r0) (hF : 0 ≤ F) (hν : 0 < ν)
    (hdens : ∀ s, 0 < s → s ≤ r0 →
      ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s) ≤ volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D))
    (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n)
    (hw : PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 w G F)
    (ht : PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 w)
    (hpos : ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), 0 ≤ w x)
    (hbd : ∃ B : ℝ, ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), w x ≤ B)
    (r : ℝ) (hr : 0 < r) (hrr : r < r0) :
    ∃ M : ℝ,
      ((M : EReal) = essSup (fun x => ((D.indicator w x : ℝ) : EReal))
        (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) ∧
        0 ≤ M ∧
        (M = 0 ∨
          (0 < M ∧
            let V := fun z : PParabolic.Space n × ℝ => M - D.indicator w z.1 + F*z.2
            PParabolic.IsWeakSupersolution p
              (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0) V ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0), 0 ≤ V z) ∧
            (∃ v : ℝ → Lp ℝ 2 (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)),
              Continuous v ∧
              ∀ t, (v t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)]
                (fun x => V (x,t))))) ∧
        (∀ x, x ∉ D → D.indicator w x = 0) ∧
        (M = 0 → ∀ ρ, 0 < ρ → ρ ≤ r →
          essSup (fun x => ((D.indicator w x : ℝ) : EReal))
            (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)) ≤ 0)) := by
  obtain ⟨M, hM⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.zero_extension_at_radius hn p D ho hl x0 hx r0 F ν hr0 hF hν
    hdens w G hw ht hpos hbd r hr hrr
  rcases hM with ⟨⟨hSup, hMnonneg, hBranch⟩, hOutside⟩
  refine ⟨M, hSup, hMnonneg, ?_, hOutside, ?_⟩
  · rcases hBranch with hZero | hPositive
    · exact Or.inl hZero
    · rcases hPositive with ⟨hMpos, hWeak, hVnonneg, _hEnergy, _hBound,
        hPath, _hInitial, _hDensity⟩
      exact Or.inr ⟨hMpos, hWeak, hVnonneg, hPath⟩
  · intro hZero ρ hρ hρr
    have hBall : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r := by
      intro x hxρ
      change PParabolic.spatialLength (x - x0) < ρ at hxρ
      change PParabolic.spatialLength (x - x0) < r
      exact lt_of_lt_of_le hxρ hρr
    obtain ⟨B, hB⟩ := hbd
    have hpos0 : ∀ᵐ x ∂volume, x ∈ D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 → 0 ≤ w x :=
      (ae_restrict_iff' (ho.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hpos
    have hbound0 : ∀ᵐ x ∂volume, x ∈ D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 → w x ≤ B :=
      (ae_restrict_iff' (ho.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r0)).measurableSet).mp hB
    have hposR : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r),
        0 ≤ D.indicator w x := by
      filter_upwards [ae_mono Measure.restrict_le_self hpos0,
        ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet] with x hx hxR
      by_cases hxD : x ∈ D
      · simp only [indicator_of_mem hxD]
        exact hx ⟨hxD, hxR.trans hrr⟩
      · simp only [indicator_of_notMem hxD, le_rfl]
    have hboundR : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r),
        D.indicator w x ≤ max B 0 := by
      filter_upwards [ae_mono Measure.restrict_le_self hbound0,
        ae_restrict_mem (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).measurableSet] with x hx hxR
      by_cases hxD : x ∈ D
      · simp only [indicator_of_mem hxD]
        exact (hx ⟨hxD, hxR.trans hrr⟩).trans (le_max_left _ _)
      · simp only [indicator_of_notMem hxD]
        exact le_max_right _ _
    have hsmallLow : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ),
        (0 : EReal) ≤ ((D.indicator w x : ℝ) : EReal) := by
      filter_upwards [ae_mono
        (Measure.restrict_mono_set volume (fun _ hx => hx.trans_le hρr)) hposR] with x hx
      exact EReal.coe_le_coe_iff.mpr hx
    have hlargeUp : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r),
        ((D.indicator w x : ℝ) : EReal) ≤ (max B 0 : EReal) := by
      filter_upwards [hboundR] with x hx
      exact EReal.coe_le_coe_iff.mpr hx
    have hball : (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ).Nonempty := by
      refine ⟨x0, ?_⟩
      simpa only [PParabolic.Elliptic.Internal.Comparison.centeredBall, mem_ofPred_eq, sub_self, PParabolic.spatialLength,
        Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
        Real.sqrt_zero] using hρ
    have hμ : volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ) ≠ 0 := by
      intro hzero
      exact (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 ρ).measure_pos volume hball |>.ne'
        (Measure.restrict_eq_zero.mp hzero)
    have hnebot : (ae (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ))).NeBot :=
      ae_neBot.mpr hμ
    have hMono := essSup_mono_measure'
      (Measure.restrict_mono_set volume hBall)
      (@IsBoundedUnder.isCoboundedUnder_le _ _ _ _ _ hnebot
        (isBoundedUnder_of_eventually_ge hsmallLow))
      (isBoundedUnder_of_eventually_le hlargeUp)
    calc
      essSup (fun x => ((D.indicator w x : ℝ) : EReal))
          (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)) ≤
          essSup (fun x => ((D.indicator w x : ℝ) : EReal))
            (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)) := hMono
      _ = (M : EReal) := hSup.symm
      _ = 0 := by simp [hZero]

end Wiener.Resolutivity.Dirichlet
