/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MovingBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
public import PParabolic.Regularity.Degenerate.SourceEnergyData
public import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
public import PParabolic.Regularity.Singular.PlateauBarrier
public import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.Regularity.Degenerate.MovingLayerComparison
public import PParabolic.Regularity.Singular.GoodBottomComparisonSource
public import PParabolic.Regularity.Singular.Lower.RawOrder
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.LocalEnergy

/-- Every identified energy slice of the original plateau propagation. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.exists_plateau_every_energy_slice (n : ℕ) (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val}) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (R b s S : ℝ) (hR : 0 < R), 0 < b → s < S →
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p.val (PParabolic.euclideanBall R ×ˢ Ioo s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
        0 ≤ v y ∧ v y ≤ M) →
      PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p.val R s S v G → PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v →
      (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (R/2) ×ˢ
        Ioo s (min S (s+κ*b^(2-p.val.val)*R^p.val.val))), b ≤ v y) ∧
      (∀ t ∈ Ioo s (min S (s+κ*b^(2-p.val.val)*R^p.val.val)),
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall (R/2)) v t (-1) →
          ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (R/2)), b ≤ v (x,t)) ∧
      (∀ c : ℝ, s < c → c < S →
        ∀ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (R/2)) s c,
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c,
          (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (R/2))]
            (P.interior t : PParabolic.Space n → ℝ)) →
        ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime s c, s < t.val → t.val < min S (s+κ*b^(2-p.val.val)*R^p.val.val) →
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (R/2)), b ≤ P t x) ∧
      (∀ y : PParabolic.euclideanBall (R/2) ×ˢ Ioo s
          (min S (s+κ*b^(2-p.val.val)*R^p.val.val)),
        (b : EReal) ≤ PParabolic.essLiminf (PParabolic.euclideanBall R ×ˢ Ioo s S) v
          ⟨y.val, ⟨lt_trans y.property.1 (by linarith : R/2 < R),
            y.property.2.1, lt_of_lt_of_le y.property.2.2 (min_le_left _ _)⟩⟩) := by
  obtain ⟨K, hK, hcomparison⟩ := PParabolic.Regularity.Internal.LocalEnergy.exists_moving_layer_comparison n hn p
  let κ : ℝ := (2^p.val.val*K)⁻¹
  have htwo : 0 < (2:ℝ)^p.val.val := Real.rpow_pos_of_pos (by norm_num) _
  have hκ : 0 < κ := by
    dsimp only [κ]
    exact inv_pos.mpr (mul_pos htwo hK)
  refine ⟨κ, hκ, ?_⟩
  intro R b s S hR hb hsS v G hraw hbounded hsource htrace
  obtain ⟨M, hbound⟩ := hbounded
  obtain ⟨_henergy, _hprofile, _hcanonical, hae⟩ :=
    hcomparison R b s S hR hb hsS v G hraw ⟨M, hbound⟩ hsource htrace
  let stop : ℝ := min S (s+(2^p.val.val*K)⁻¹*b^(2-p.val.val)*R^p.val.val)
  have hstop : s < stop := by
    dsimp only [stop]
    apply lt_min hsS
    have hden : 0 < (2^p.val.val*K) := mul_pos htwo hK
    have hbpow : 0 < b^(2-p.val.val) := Real.rpow_pos_of_pos hb _
    have hRpow : 0 < R^p.val.val := Real.rpow_pos_of_pos hR _
    exact lt_add_of_pos_right _ (mul_pos (mul_pos (inv_pos.mpr hden) hbpow) hRpow)
  have haeStop : ∀ᵐ y ∂volume.restrict
      (PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s stop), b ≤ v y := by
    simpa only [stop] using hae
  have hΩ : PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s stop ⊆
      PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S := by
    intro y hy
    exact ⟨hy.1.trans (by linarith : R/2 < R), hy.2.1,
      lt_of_lt_of_le hy.2.2 (min_le_left _ _)⟩
  have hrawMeas : AEStronglyMeasurable v
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (R/2)) s stop) := by
    rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
    exact hraw.1.1.mono_measure (Measure.restrict_mono hΩ le_rfl)
  have hrawSections : ∀ᵐ t ∂volume.restrict (Ioo s stop),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (R/2)), b ≤ v (x,t) := by
    have hprod : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.euclideanBall (n := n) (R/2)) s stop, b ≤ v y := by
      rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
      exact haeStop
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hprod
  have hcanon : ∀ y : PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s stop,
      (b : EReal) ≤ PParabolic.essLiminf
        (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S) v
        ⟨y.val, hΩ y.property⟩ := by
    intro y
    let z : PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S := ⟨y.val, hΩ y.property⟩
    exact PParabolic.Regularity.LocalEnergy.Singular.Lower.continuous_time_lower_le_essLiminf
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S)
      (PParabolic.euclideanBall (n := n) (R/2)) (PParabolic.Analysis.isOpen_euclideanBall (R/2)) s stop v
      (fun _ => b) continuous_const hrawMeas hrawSections z y.property
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [κ, stop] using hae
  · intro t ht hslice
    have hsub : PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s t ⊆
        PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s stop := by
      intro y hy
      exact ⟨hy.1, hy.2.1, hy.2.2.trans ht.2⟩
    have hAE : ∀ᵐ y ∂volume.restrict
        (PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s t), b ≤ v y :=
      ae_mono (Measure.restrict_mono hsub le_rfl) haeStop
    have hnonneg : ∀ᵐ y ∂volume.restrict
        (PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s t), 0 ≤ v y-b :=
      hAE.mono (fun _ hy => sub_nonneg.mpr hy)
    let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) (R/2))) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (R/2)).measure_lt_top.ne
    have hsliceSub : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice
        (PParabolic.euclideanBall (n := n) (R/2)) (fun y => v y-b) t (-1) := by
      change MemLp (fun x => v (x,t)-b) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) (R/2))) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ a in Ioo 0 h, eLpNorm
            (fun x => v (x,t+(-1)*a)-b-(v (x,t)-b)) 2
            (volume.restrict (PParabolic.euclideanBall (n := n) (R/2))))
          (𝓝[>] 0) (𝓝 0)
      refine ⟨hslice.1.sub (memLp_const b), ?_⟩
      simpa only [sub_sub_sub_cancel_right, neg_one_mul, add_neg] using hslice.2
    have hsliceShift : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h, eLpNorm
          (fun x => v (x,t-a)-b-(v (x,t)-b)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) (R/2))))
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [neg_one_mul, sub_eq_add_neg] using hsliceSub.2
    have horder := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.nonneg_left_l2_slice
      (PParabolic.euclideanBall (n := n) (R/2)) s t ht.1 (fun y => v y-b) hnonneg hsliceSub.1 hsliceShift
    filter_upwards [horder] with x hx
    exact sub_nonneg.mp hx
  · intro c hsc hcS P hshare t ht htop
    let c₀ : ℝ := min c stop
    have hc₀s : s < c₀ := by dsimp only [c₀]; exact lt_min hsc hstop
    have hc₀c : c₀ ≤ c := by dsimp only [c₀]; exact min_le_left _ _
    have hc₀stop : c₀ ≤ stop := by dsimp only [c₀]; exact min_le_right _ _
    let Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (R/2)) s c₀ :=
      P.restrictHorizon hc₀c
    have hAE₀ : ∀ᵐ y ∂volume.restrict
        (PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s c₀), b ≤ v y := by
      apply ae_mono (Measure.restrict_mono ?_ le_rfl) haeStop
      intro y hy
      exact ⟨hy.1, hy.2.1, hy.2.2.trans_le hc₀stop⟩
    have hbounds₀ : ∀ᵐ y ∂volume.restrict
        (PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s c₀), 0 ≤ v y ∧ v y ≤ M := by
      apply ae_mono (Measure.restrict_mono ?_ le_rfl) hbound
      intro y hy
      exact ⟨hy.1.trans (by linarith : R/2 < R), hy.2.1,
        lt_of_lt_of_le hy.2.2 (le_trans hc₀stop (min_le_left _ _))⟩
    have hpair₀ : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.euclideanBall (n := n) (R/2)) s c₀, b ≤ v y ∧ v y ≤ M := by
      rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict]
      filter_upwards [hAE₀, hbounds₀] with y hlow hbounds
      exact ⟨hlow, hbounds.2⟩
    have hsections₀ : ∀ᵐ u ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c₀,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (R/2)),
          b ≤ v (x,u.val) ∧ v (x,u.val) ≤ M :=
      (ae_restrict_iff_subtype measurableSet_Ioo).mp
        (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hpair₀)
    have hshare₀ : ∀ᵐ u ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c₀,
        (fun x => v (x,u.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (R/2))]
          (Q.interior u : PParabolic.Space n → ℝ) := by
      have hrestrict :=
        QuasiMeasurePreserving.ae
          (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion (b := s) hc₀c) hshare
      filter_upwards [hrestrict] with u hu
      simpa [Q, PParabolic.FunctionSpaces.Evolution.HPath.interior_restrictHorizon, PParabolic.Existence.Evolution.horizonTimeInclusion] using hu
    have hPbounds : ∀ᵐ u ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s c₀,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (R/2)),
          b ≤ (Q.interior u : PParabolic.Space n → ℝ) x ∧
            (Q.interior u : PParabolic.Space n → ℝ) x ≤ M := by
      filter_upwards [hsections₀, hshare₀] with u hu hs
      filter_upwards [hu, hs] with x hx hEq
      constructor
      · rw [← hEq]
        exact hx.1
      · rw [← hEq]
        exact hx.2
    have hfinite : IsFiniteMeasure
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (R/2))) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (R/2)).measure_lt_top.ne
    have hall := PParabolic.Regularity.Internal.LocalEnergy.Singular.HPath.bounds_of_interior_ae_bounds
      hc₀s Q hfinite b M hPbounds
    let u : PParabolic.FunctionSpaces.Evolution.ClosedTime s c₀ :=
      ⟨t.val, t.property.1, le_min t.property.2 htop.le⟩
    have hu := hall u
    have huval : PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hc₀c u = t := by
      apply Subtype.ext
      rfl
    have htarget : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (R/2)),
        b ≤ P t x := by
      have hq : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (R/2)),
          b ≤ P (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hc₀c u) x ∧
            P (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hc₀c u) x ≤ M := by
        change ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (R/2)),
          b ≤ (Q u : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (R/2))) x ∧
            (Q u : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (n := n) (R/2))) x ≤ M at hu
        exact hu
      rw [huval] at hq
      exact hq.mono (fun _ hx => hx.1)
    exact htarget
  · intro y
    exact hcanon y

end Wiener.LocalEnergy
end
