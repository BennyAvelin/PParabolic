/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.Necessity.CompactPotentialPenaltyIdentification
import PParabolic.Obstacle.Penalty.SmoothObstacleWeakLimit
import PParabolic.Obstacle.Penalty.SpatialTranslation
import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.Obstacle.Penalty.LiteralPenaltyTransfer
import PParabolic.Existence.CauchyDirichlet.Uniqueness
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Capacity.CompactReduction
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal ContDiff
private theorem uniform_mass_from_common_support {n : ℕ} (p : PParabolic.Exponent)
    (Q K : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (hK : IsCompact K) (hKQ : K ⊆ Q)
    (a : ℝ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (μ : Measure Q) (S : Set (PParabolic.Space n × ℝ)),
        PParabolic.IsWeakSupersolutionWith p Q u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        (∀ᵐ z ∂volume.restrict Q, u z ≤ a) →
        IsLocallyFiniteMeasure μ → Measure.Regular μ →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume) =
            ∫ z : Q, φ.val z.val ∂μ) →
        S ⊆ K → μ (Subtype.val ⁻¹' S) ≤ ENNReal.ofReal B := by
  obtain ⟨B,hB,hall⟩ := PParabolic.IsWeakSupersolutionWith.Internal.uniform_original_gradient_source_mass_compact
    (p := p) hQ a hK hKQ
  refine ⟨B,hB,?_⟩
  intro u G μ S hu hu0 hua hμloc hμreg hrepr hSK
  obtain ⟨μ',hμ'loc,hμ'reg,hrepr',hmass⟩ := hall hu hu0 hua
  have hint := ((PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hu) hQ)).1
  obtain ⟨ρ,_hρ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p Q hQ u (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hu))
  have hμprop : IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ H, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q u H ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ) (volume.restrict Q) ∧
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z) = ∫ z : Q, φ.val z.val ∂μ := by
    exact ⟨hμloc,hμreg,G,hu.1.hasCoherentSpatialGradient,fun φ => ⟨hint φ,hrepr φ⟩⟩
  have hμ'prop : IsLocallyFiniteMeasure μ' ∧ Measure.Regular μ' ∧
      ∃ H, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q u H ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ) (volume.restrict Q) ∧
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z) = ∫ z : Q, φ.val z.val ∂μ' := by
    exact ⟨hμ'loc,hμ'reg,G,hu.1.hasCoherentSpatialGradient,fun φ => ⟨hint φ,hrepr' φ⟩⟩
  have heq : μ = μ' := (huniq μ hμprop).trans (huniq μ' hμ'prop).symm
  rw [heq]
  exact (measure_mono (Set.preimage_mono hSK)).trans hmass


private theorem zero_trace_of_uniform_energy_and_value_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (z : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb)
    (hz : ∀ j, MemLp (z j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (B : ℝ) (hbudget : ∀ j, (∫ t, ‖z j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B)
    (F : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (A : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hF : ∀ j, MemLp (F j) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hA : MemLp A p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hconv : Tendsto (fun j => eLpNorm (F j-A) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
      atTop (𝓝 0))
    (hrep : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (z j t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F j (x,t))
    (V : PParabolic.Space n × ℝ → ℝ) (hAvalue : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      A y = V (y.1,y.2.val)) :
    ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => V (x,t)) ∧
      (∫ t, ‖(w t).val.snd‖ ^ p.val ∂volume.restrict (Ioo b T)) ≤ B := by
  classical
  have hB := hbudget
  have hB0 : 0 ≤ B := (integral_nonneg fun t =>
    Real.rpow_nonneg (norm_nonneg (z 0 t)) _).trans (hB 0)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hconvLp : Tendsto (fun j => (hF j).toLp (F j)) atTop (𝓝 (hA.toLp A)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF A hA).mpr hconv
  let : NeZero n := ⟨by omega⟩
  obtain ⟨C,_hC,hCbound⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant p hD hb
  let S : PParabolic.FunctionSpaces.DirichletSpace hn p hD hb →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear.mkContinuous C (fun q => hCbound q.toClass)
  let J : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p hD hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    S.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  obtain ⟨e,he,_heInv⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := ℝ) p
  have hJ (j) : J ((hz j).toLp (z j)) = e ((hF j).toLp (F j)) := by
    apply Lp.ext
    filter_upwards [S.coeFn_compLpL ((hz j).toLp (z j)), (hz j).coeFn_toLp,
      he ((hF j).toLp (F j)),
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections (hF j).coeFn_toLp,hrep j]
      with t ht hzj heF hFs hs
    change (S.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ((hz j).toLp (z j))) t = _
    rw [ht,hzj]
    apply Lp.ext
    exact hs.trans (heF.trans hFs).symm
  obtain ⟨W,σ,hσ,hW⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_timeDirichlet_weak_subsequence_of_integral_bound b T z hz ⟨B,hB⟩
  have hWnorm : ‖W‖ ≤ B ^ p.val⁻¹ := by
    apply NormedSpace.norm_le_dual_bound (𝕜 := ℝ) W (Real.rpow_nonneg hB0 _)
    intro L
    apply le_of_tendsto (hW L).norm
    apply Eventually.of_forall
    intro j
    calc
      ‖L ((hz (σ j)).toLp (z (σ j)))‖ ≤
          ‖L‖ * ‖(hz (σ j)).toLp (z (σ j))‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (B ^ p.val⁻¹) := mul_le_mul_of_nonneg_left
        (PParabolic.FunctionSpaces.Internal.Evolution.norm_toLp_timeDirichlet_le_of_integral_bound b T (z (σ j)) (hz (σ j)) B (hB (σ j)))
        (norm_nonneg _)
      _ = B ^ p.val⁻¹ * ‖L‖ := mul_comm _ _
  have hWenergy : (∫ t, ‖W t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B := by
    rw [← PParabolic.Analysis.Internal.lp_norm_rpow_integral p]
    calc
      _ ≤ (B ^ p.val⁻¹) ^ p.val := Real.rpow_le_rpow (norm_nonneg _) hWnorm p.pos.le
      _ = B := Real.rpow_inv_rpow hB0 p.pos.ne'
  have hJW : J W = e (hA.toLp A) := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro L
    have hw := hW (L.comp J)
    have hstrong := (L.continuous.tendsto (e (hA.toLp A))).comp
      (((e.continuous.tendsto (hA.toLp A)).comp hconvLp).comp hσ.tendsto_atTop)
    change Tendsto (fun j => L (J ((hz (σ j)).toLp (z (σ j))))) atTop (𝓝 (L (J W))) at hw
    simp only [hJ] at hw
    exact tendsto_nhds_unique hw hstrong
  have hsect : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (W t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t.val) := by
    have hS := S.coeFn_compLpL W
    change ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, J W t = S (W t) at hS
    rw [hJW] at hS
    filter_upwards [hS,he (hA.toLp A),PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hA.coeFn_toLp]
      with t ht heA hAt
    rw [ht] at heA
    exact (heA.trans hAt).trans (Eventually.of_forall fun x => hAvalue (x,t))
  let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := hD) (hb := hb)
  let wT : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ZeroTraceClass p hD := fun t => E (W t)
  have hwT : MemLp wT p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := E.toContinuousLinearMap.comp_memLp' (Lp.memLp W)
  let w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD := Function.extend (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) wT (fun _ => 0)
  have hwe (t : PParabolic.FunctionSpaces.Evolution.Time b T) : w t.val = wT t := Subtype.val_injective.extend_apply _ _ t
  have hwm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (memLp_congr_ae (Eventually.of_forall hwe)).mpr hwT
  have htraceEnergy : (∫ t, ‖(w t).val.snd‖ ^ p.val ∂volume.restrict (Ioo b T)) ≤ B := by
    rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => ‖(w t).val.snd‖ ^ p.val)]
    calc
      _ = ∫ t, ‖W t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [hwe t]
        change ‖(W t).gradientLp‖ ^ p.val = ‖W t‖ ^ p.val
        rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient]
      _ ≤ B := hWenergy
  refine ⟨w,PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp hwm,?_,htraceEnergy⟩
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
  filter_upwards [hsect] with t ht
  rw [hwe t]
  exact ht


private theorem compact_support_has_inner_radius {n : ℕ} (R b T : ℝ) (hR : 0 < R)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ K ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T := by
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  obtain ⟨χ,_hχ,hcχ,hsχ,_hχ01,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hQ hKQ
  have hKχ : K ⊆ tsupport χ := by
    intro z hz
    apply subset_closure
    change χ z ≠ 0
    rw [hχone.self_of_nhdsSet z hz]
    norm_num
  obtain ⟨r,hr,hrR,hsr⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_obstacle_inner_support_radius R b T hR χ hcχ hsχ
  refine ⟨r,hr,hrR,?_⟩
  intro z hz
  exact ⟨(hsr (hKχ hz)).1, (hKQ hz).2⟩


private theorem uniform_real_mass_from_common_support {n : ℕ} (p : PParabolic.Exponent)
    (Q K : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (hK : IsCompact K) (hKQ : K ⊆ Q)
    (a : ℝ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (μ : Measure Q) (S : Set (PParabolic.Space n × ℝ)) (I : ℝ),
        PParabolic.IsWeakSupersolutionWith p Q u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        (∀ᵐ z ∂volume.restrict Q, u z ≤ a) →
        IsLocallyFiniteMeasure μ → Measure.Regular μ →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume) =
            ∫ z : Q, φ.val z.val ∂μ) →
        S ⊆ K → ENNReal.ofReal I = μ (Subtype.val ⁻¹' S) → I ≤ B := by
  obtain ⟨B,hB,hall⟩ := uniform_mass_from_common_support p Q K hQ hK hKQ a
  refine ⟨B,hB,?_⟩
  intro u G μ S I hu hu0 hua hμloc hμreg hrepr hSK hI
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [hI]
  exact hall u G μ S hu hu0 hua hμloc hμreg hrepr hSK

private theorem profile_budget_of_source_mass {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (a B : ℝ) (ha : 0 ≤ a)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (z t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => G (x,t))
    (F W : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hF : Integrable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hFW : Integrable (fun y => F y * W y) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hF0 : ∀ y, 0 ≤ F y)
    (hWa : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, W y ≤ a)
    (hMass : (∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ B)
    (hEnergy : (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ∫ y, F y * W y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :
    (∫ t, ‖z t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a*B := by
  have hprof : (∫ t, ‖z t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x, ‖G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [hrep] with t ht
    rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient,PParabolic.Analysis.Internal.lp_norm_rpow_integral p]
    exact integral_congr_ae (ht.mono fun x hx =>
      congrArg (fun q : PParabolic.HilbertVec n => ‖q‖ ^ p.val) hx)
  have hwork : (∫ y, F y * W y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ a*B := by
    calc
      _ ≤ ∫ y, a*F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
        integral_mono_ae hFW (hF.const_mul a) (hWa.mono fun y hy => by
          nlinarith [hF0 y])
      _ = a*(∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := integral_const_mul _ _
      _ ≤ a*B := mul_le_mul_of_nonneg_left hMass ha
  rw [hprof]
  exact hEnergy.trans hwork


private theorem literal_and_clipped_penalty_representatives_equal {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R b T a : ℝ) (hbT : b < T) (ha : 0 ≤ a) (N : ℕ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hbT 0 (fun x t s => (N : ℝ)*max (ψ (x,t.val)-s) 0) u₁)
    (hu₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u₂)
    (v₁ v₂ : PParabolic.Space n × ℝ → ℝ)
    (hc₁ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ContinuousOn (fun x => v₁ (x,t.val)) (PParabolic.euclideanBall R))
    (hc₂ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ContinuousOn (fun x => v₂ (x,t.val)) (PParabolic.euclideanBall R))
    (hr₁ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), v₁ (x,t.val) = u₁ t x)
    (hr₂ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), v₂ (x,t.val) = u₂ t x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x ∈ PParabolic.euclideanBall R, v₁ (x,t.val) = v₂ (x,t.val) := by
  have hclip := (PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    hp b T hbT N ψ u₁ hu₁).2
  have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction
    (D := PParabolic.euclideanBall R) (b := b) (T := T) N a ha ψ hψ hbψ
  have hpath : u₁ = u₂ := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp hbT hg hclip hu₂
  intro t x hx
  have hae : (fun y => v₁ (y,t.val)-v₂ (y,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hr₁ t,hr₂ t] with y hy₁ hy₂
    rw [hy₁,hy₂,hpath,sub_self]
  have hpoint := Measure.eqOn_open_of_ae_eq hae (PParabolic.Analysis.isOpen_euclideanBall R)
    ((hc₁ t).sub (hc₂ t)) continuousOn_const hx
  exact sub_eq_zero.mp hpoint


private theorem smooth_penalty_profiles_with_common_budget {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R b T a : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ K → (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
        ∃ (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
          (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
          (z : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.Time b T →
            PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
          (L : {y : PParabolic.Space n × ℝ // y ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} → ℝ),
          (∀ i, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hp hbT 0 (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) (u i)) ∧
          (∀ i, ContinuousOn (U i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
              U i (x,t.val) = u i t x) ∧
            (∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t) ∧ U i (x,t) ≤ a)) ∧
          (∀ i, MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) p.q
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T)) ∧
          (∀ i, MemLp (z i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
          (∀ i, (∫ t, ‖z i t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a*B) ∧
          (∀ i, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (z i t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => U i (x,t.val)) ∧
          Continuous L ∧ TendstoUniformly (fun j y => U ⟨j+1,by omega⟩ y.1) L atTop := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let Kc : Set (PParabolic.Space n × ℝ) := {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  obtain ⟨r,hr,hrR,hKr⟩ := compact_support_has_inner_radius R b T hR K hK hKQ
  obtain ⟨B,hB,hBmass⟩ := uniform_real_mass_from_common_support p Q K hQ hK hKQ a
  refine ⟨B,hB,?_⟩
  intro ψ hψ hcψ hsψK hbψ
  have hsψr : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T := hsψK.trans hKr
  obtain ⟨u,U,_CS,z,G,μ,hOriginal,_hCS,hData,_hMassOld,hEnergy,hTail⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_weak_limit_complete_original hn p R a r b T hR ha hr hrR hbT hp
      ψ hψ hcψ hsψr hbψ
  obtain ⟨hsol,_huniq,_hbounds,_hcap,hprops,_horder,_hcontact,_hlimit⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactOriginalResult_unpack hn p R a r b T hbT hp ψ u U hOriginal
  obtain ⟨L,_H,hLc,hLlim,hraw,_hrest⟩ := hTail
  have hprofile (i : {N : ℕ // 1 ≤ N}) :
      MemLp (z i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∫ t, ‖z i t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a*B ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (z i t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => U i (x,t.val)) := by
    rcases hData i with ⟨hjoint,hshare,hμloc,hμreg,hrepr,hmass⟩
    rcases hEnergy i with ⟨hz,hFi,hFWi,hFmass,_hWorkEq,_hMassCS,hEnergyI,_hWorkCS⟩
    rcases hprops i with ⟨_hc,_hrep,_hzero,_hbottom,hbounds,_hlip⟩
    let uraw : PParabolic.Space n × ℝ → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val))
    let graw : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)
    have hu0 : ∀ᵐ y ∂volume.restrict Q, 0 ≤ uraw y := by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with y hy
      simpa only [uraw,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,dif_pos hy.2] using
        (hbounds y.2 ⟨hy.2.1.le,hy.2.2.le⟩ y.1).1
    have hua : ∀ᵐ y ∂volume.restrict Q, uraw y ≤ a := by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with y hy
      simpa only [uraw,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,dif_pos hy.2] using
        (hbounds y.2 ⟨hy.2.1.le,hy.2.2.le⟩ y.1).2
    have hrepr' (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uraw graw φ.val y ∂volume) =
          ∫ y : Q, φ.val y.val ∂(μ i) := by
      calc
        _ = ∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) graw φ.val y ∂volume := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hQ.measurableSet] with y hy
          simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,uraw,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,hy.2]
        _ = _ := hrepr φ
    have hI : (∫ y, (i.val:ℝ)*max (ψ y-U i y) 0 ∂volume.restrict Q) ≤ B :=
      hBmass uraw graw (μ i) (tsupport ψ) _ (hraw i) hu0 hua hμloc hμreg
        hrepr' hsψK hmass
    let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
      (i.val:ℝ)*max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0
    let W : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => U i (y.1,y.2.val)
    have hWa : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T, W y ≤ a :=
      Eventually.of_forall fun y => (hbounds y.2.val ⟨y.2.property.1.le,y.2.property.2.le⟩ y.1).2
    have hGrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (z i t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => G i (x,t) := by
      filter_upwards [hjoint.2.2] with t ht
      exact ht.2.symm
    have hFbound : (∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ B := by
      rw [hFmass]
      exact hI
    have hbudget : (∫ t, ‖z i t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a*B :=
      profile_budget_of_source_mass hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        a B ha (z i) (G i) hGrep F W hFi hFWi
        (fun y => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) hWa hFbound hEnergyI
    have hscalar : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (z i t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => U i (x,t.val) := by
      filter_upwards [hshare,hjoint.2.2] with t ht hr
      exact ((z i t).toValueLp_ae hp).symm.trans (by rw [ht]; exact hr.1.symm)
    exact ⟨hz,hbudget,hscalar⟩
  have hmem (i : {N : ℕ // 1 ≤ N}) :
      MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T) := inferInstanceAs
      (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    apply MemLp.of_bound (hData i).1.1 a
    apply Eventually.of_forall
    intro y
    rcases hprops i with ⟨_,_,_,_,hbounds,_⟩
    have hv := hbounds y.2.val ⟨y.2.property.1.le,y.2.property.2.le⟩ y.1
    rw [Real.norm_eq_abs,abs_of_nonneg hv.1]
    exact hv.2
  refine ⟨u,U,z,L,hsol,?_,hmem,(fun i => (hprofile i).1),
    (fun i => (hprofile i).2.1),(fun i => (hprofile i).2.2),hLc,hLlim⟩
  intro i
  rcases hprops i with ⟨hc,hrep,_hzero,_hbottom,hbounds,_hlip⟩
  exact ⟨hc,hrep,hbounds⟩


private theorem smooth_and_literal_penalty_limits_equal {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R b T a : ℝ) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (U : PParabolic.Space n × ℝ → ℝ) (hS : (let C := closure (PParabolic.euclideanBall R) ×ˢ Icc b T;
      ∃ (uS : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T) (vS : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (uS j)) ∧
        (∀ j, ContinuousOn (vS j) C ∧ ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), vS j (x,t.val) = uS j t x) ∧
        TendstoUniformlyOn vS U atTop C))
    (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (v : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
    (L : {y : PParabolic.Space n × ℝ // y ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} → ℝ)
    (hsol : ∀ i, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hbT 0 (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) (u i))
    (hprops : ∀ i, ContinuousOn (v i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        v i (x,t.val) = u i t x))
    (hL : TendstoUniformly (fun j y => v ⟨j+1,by omega⟩ y.1) L atTop) :
    ∀ (y : PParabolic.Space n × ℝ) (_hy : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hyK : y ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)), L ⟨y,hyK⟩ = U y := by
  obtain ⟨uS,vS,hsolS,hrepS,hlimS⟩ := hS
  have heq (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall R) :
      v ⟨j+1,by omega⟩ (x,t.val) = vS j (x,t.val) := by
    let i : {N : ℕ // 1 ≤ N} := ⟨j+1,by omega⟩
    have hc₁ (t' : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
        ContinuousOn (fun x => v i (x,t'.val)) (PParabolic.euclideanBall R) := by
      let f : PParabolic.Space n → PParabolic.Space n × ℝ := fun x => (x,t'.val)
      have hf : Continuous f := continuous_id.prodMk continuous_const
      change ContinuousOn (v i ∘ f) (PParabolic.euclideanBall R)
      apply (hprops i).1.comp hf.continuousOn
      intro x hx
      exact ⟨le_of_lt (show PParabolic.spatialLength x < R from hx),t'.property⟩
    have hc₂ (t' : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
        ContinuousOn (fun x => vS j (x,t'.val)) (PParabolic.euclideanBall R) := by
      let f : PParabolic.Space n → PParabolic.Space n × ℝ := fun x => (x,t'.val)
      have hf : Continuous f := continuous_id.prodMk continuous_const
      change ContinuousOn (vS j ∘ f) (PParabolic.euclideanBall R)
      apply (hrepS j).1.comp hf.continuousOn
      intro x hx
      exact ⟨subset_closure hx,t'.property⟩
    exact literal_and_clipped_penalty_representatives_equal hn p hp R b T a hbT ha (j+1)
      ψ hψ hbψ (u i) (uS j) (hsol i) (hsolS j) (v i) (vS j)
      hc₁ hc₂
      (hprops i).2 (hrepS j).2 t x hx
  intro y hy hyK
  let t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨y.2,⟨hy.2.1.le,hy.2.2.le⟩⟩
  have hP := hL.tendsto_at ⟨y,hyK⟩
  have hU := hlimS.tendsto_at (show y ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T from
    ⟨subset_closure hy.1,⟨hy.2.1.le,hy.2.2.le⟩⟩)
  have hseq : (fun j => v ⟨j+1,by omega⟩ y) = fun j => vS j y := by
    funext j
    simpa only [t] using heq j t y.1 hy.1
  rw [hseq] at hP
  exact tendsto_nhds_unique hP hU

/-- A common source compact set fixes a full-ball zero-trace energy budget
before the smooth obstacle is selected. The profile represents its exact
continuation reduction. -/
theorem _root_.PParabolic.Capacity.Internal.Comparison.smooth_continuation_obstacle_common_trace_budget {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b T a : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSQ : S ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ S → (∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) →
      ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
        MemLp w p.q (volume.restrict (Ioo b T)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            fun x => (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ (x,t)).toReal) ∧
        (∫ t, ‖(w t).val.snd‖ ^ p.val ∂volume.restrict (Ioo b T)) ≤ a*B := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
    rcases hp with hp | hp
    · exact (div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)).trans hp.1
    · have ht : 2*(n:ℝ)/((n:ℝ)+2) < 2 :=
        (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2)).2 (by nlinarith)
      exact ht.trans hp
  obtain ⟨B,hB,hfamily⟩ := Wiener.Comparison.smooth_penalty_profiles_with_common_budget
    hn p hpE R b T a hR hbT ha S hS hSQ
  refine ⟨B,hB,?_⟩
  intro ψ hψ hcψ hsψ hbψ
  obtain ⟨hpE',uS,vS,U,hsolS,hrepS,hlimS,hUc,hUw,hUb,hUred,_hUfinite⟩ :=
    PParabolic.Obstacle.Internal.Comparison.smooth_continuation_obstacle_penalized_limit_source hn p hp R b T a hR hbT ha
      ψ hψ hcψ (hsψ.trans hSQ) hbψ
  have hproof : hpE' = hpE := Subsingleton.elim _ _
  subst hpE'
  obtain ⟨uP,vP,zP,L,hsolP,hpropsP,hmemP,hzmP,hbudgetP,hrepP,_hLcP,hLlimP⟩ :=
    hfamily ψ hψ hcψ hsψ hbψ
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  let Kc : Set (PParabolic.Space n × ℝ) := {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T
  have hD : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
  have hDb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall R
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hQΩ : Q ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b := fun z hz => ⟨hz.1,hz.2.1⟩
  have hQK : Q ⊆ Kc := fun z hz =>
    ⟨le_of_lt (show PParabolic.spatialLength z.1 < R from hz.1),hz.2.1.le,hz.2.2.le⟩
  have hident (y : PParabolic.Space n × ℝ) (hy : y ∈ Q) (hyK : y ∈ Kc) :
      L ⟨y,hyK⟩ = U y :=
    Wiener.Comparison.smooth_and_literal_penalty_limits_equal hn p hpE R b T a hbT ha ψ hψ.continuous hbψ
      U ⟨uS,vS,hsolS,hrepS,hlimS⟩ uP vP L hsolP
      (fun i => ⟨(hpropsP i).1,(hpropsP i).2.1⟩) hLlimP y hy hyK
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hmemD : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, y.1 ∈ D := by
    apply (Measure.ae_prod_iff_ae_ae (hD.measurableSet.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact Eventually.of_forall fun _ => hx
  let F : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun j y => vP ⟨j+1,by omega⟩ (y.1,y.2.val)
  let A : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => U (y.1,y.2.val)
  let Z : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb := fun j => zP ⟨j+1,by omega⟩
  have hFm (j : ℕ) : MemLp (F j) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    hmemP ⟨j+1,by omega⟩
  have hAm : MemLp A p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Q := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    have hval : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
      rw [hμ]
      exact hUw.1.1.mono_measure (Measure.restrict_mono hQΩ le_rfl)
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T] at hval
    have hm := (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp hval
    apply MemLp.of_bound hm a
    filter_upwards [hmemD] with y hy
    have hu := hUb (y.1,y.2.val) ⟨hy,y.2.property.1⟩
    change ‖U (y.1,y.2.val)‖ ≤ a
    rw [Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact hu.2.1
  have hpoint : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      Tendsto (fun j => F j y) atTop (𝓝 (A y)) := by
    filter_upwards [hmemD] with y hy
    have hyQ : (y.1,y.2.val) ∈ Q := ⟨hy,y.2.property⟩
    have hh := hLlimP.tendsto_at ⟨(y.1,y.2.val),hQK hyQ⟩
    rw [hident (y.1,y.2.val) hyQ (hQK hyQ)] at hh
    exact hh
  have hdom (j : ℕ) : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖F j y‖ ≤ ‖(a : ℝ)‖ := by
    apply Eventually.of_forall
    intro y
    have hh := (hpropsP ⟨j+1,by omega⟩).2.2 y.2.val
      ⟨y.2.property.1.le,y.2.property.2.le⟩ y.1
    change ‖vP ⟨j+1,by omega⟩ (y.1,y.2.val)‖ ≤ ‖(a : ℝ)‖
    rw [Real.norm_eq_abs,abs_of_nonneg hh.1,Real.norm_eq_abs,abs_of_nonneg ha]
    exact hh.2
  have hconv : Tendsto (fun j => eLpNorm (F j-A) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
      atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun j => (hFm j).aestronglyMeasurable) hAm (memLp_const a) hdom hpoint
  obtain ⟨w,hwm,hwrep,henergy⟩ := Wiener.Comparison.zero_trace_of_uniform_energy_and_value_limit
    hn p hD hDb b T Z (fun j => hzmP ⟨j+1,by omega⟩) (a*B)
    (fun j => hbudgetP ⟨j+1,by omega⟩) F A hFm hAm hconv
    (fun j => hrepP ⟨j+1,by omega⟩) U (fun _ => rfl)
  refine ⟨w,hwm,?_,henergy⟩
  filter_upwards [hwrep,ae_restrict_mem measurableSet_Ioo] with t ht htime
  filter_upwards [ht,ae_restrict_mem hD.measurableSet] with x hx hxD
  have he := congrArg EReal.toReal (hUred (x,t) ⟨hxD,htime.1⟩)
  exact hx.trans (by simpa only [EReal.toReal_coe] using he)

end Wiener.Comparison
