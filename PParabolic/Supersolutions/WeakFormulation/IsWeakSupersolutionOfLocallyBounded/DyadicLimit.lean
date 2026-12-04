/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.BoxFrame
public import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.DyadicCells
import PParabolic.Analysis.Geometry.ComparisonGeometry
import PParabolic.Equation.Weak.Affine.OpenDomainAddConstant
import PParabolic.Equation.Weak.DomainLocality
import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.DyadicComparison
import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.DyadicEnergy
import PParabolic.Supersolutions.WeakFormulation.IsWeakSupersolutionOfLocallyBounded.DyadicGridEquation
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The final weak supersolution and almost-everywhere limit of the selected
continuous dyadic fill family.-/

public section
set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded

private theorem dyadic_cell_scale_tendsto_zero {ell₀ : ℝ} :
    Tendsto (fun k : ℕ => ell₀ / ((2 ^ k : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hden : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  simpa using tendsto_const_nhds.div_atTop hden

private theorem integral_rate_tendstoInMeasure {n : ℕ}
    (S K : Set (PParabolic.Space n × ℝ)) (p : PParabolic.Exponent)
    (k₀ k₁ : ℕ) (ell₀ C : ℝ) (f : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hKcompact : IsCompact K) (hSmeas : MeasurableSet S) (hSK : S ⊆ K)
    (hcont : ∀ k, ContinuousOn (f k) K)
    (hnonneg : ∀ k y, y ∈ S → 0 ≤ f k y)
    (hbound : ∀ k, Nat.max k₀ k₁ ≤ k →
      (∫ y in S, (f k y) ^ p.val) ≤ C * (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val) :
    TendstoInMeasure (volume.restrict S) f atTop (fun _ => 0) := by
  let μ := volume.restrict S
  have hscale : Tendsto (fun k : ℕ => ell₀ / ((2 ^ k : ℕ) : ℝ)) atTop (𝓝 0) :=
    dyadic_cell_scale_tendsto_zero
  have hscalePow : Tendsto
      (fun k : ℕ => (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val) atTop (𝓝 0) := by
    convert (Real.continuousAt_rpow_const 0 p.val (Or.inr p.pos.le)).tendsto.comp hscale using 1
    · funext k
      rfl
    · simp [Real.zero_rpow (ne_of_gt p.pos)]
  have hIntegralUpper : Tendsto
      (fun k : ℕ => C * (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val) atTop (𝓝 0) := by
    have hC : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
    simpa using hC.mul hscalePow
  let I : ℕ → ℝ := fun k => ∫ y in S, (f k y) ^ p.val
  have hI_nonneg : ∀ k, 0 ≤ I k := by
    intro k
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hSmeas] with y hy
    exact Real.rpow_nonneg (hnonneg k y hy) _
  have hI_bound : ∀ᶠ k : ℕ in atTop,
      I k ≤ C * (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val := by
    filter_upwards [eventually_atTop.2
      ⟨Nat.max k₀ k₁, fun k hk => hbound k hk⟩] with k hk
    simpa only [I] using hk
  have hrootUpper : Tendsto
      (fun k : ℕ => (C * (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val) ^ p.val⁻¹)
      atTop (𝓝 0) := by
    have hpow := hIntegralUpper
    convert (Real.continuousAt_rpow_const 0 p.val⁻¹
      (Or.inr (inv_nonneg.mpr p.pos.le))).tendsto.comp hpow using 1
    · funext k
      rfl
    · exact congrArg nhds (Real.zero_rpow (ne_of_gt (inv_pos.mpr p.pos))).symm
  have hrootUpperENN : Tendsto
      (fun k : ℕ => ENNReal.ofReal
        ((C * (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val) ^ p.val⁻¹)) atTop (𝓝 0) := by
    convert ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrootUpper using 1
    · funext k
      rfl
    · simp
  have hAES : ∀ k, AEStronglyMeasurable (f k) μ := by
    intro k
    exact (hcont k).aestronglyMeasurable_of_subset_isCompact hKcompact hSmeas hSK
  have hLp : Tendsto (fun k : ℕ => eLpNorm (f k) p.q μ) atTop (𝓝 0) := by
    have hle : ∀ᶠ k : ℕ in atTop,
        eLpNorm (f k) p.q μ ≤ ENNReal.ofReal
          ((C * (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val) ^ p.val⁻¹) := by
      filter_upwards [hI_bound] with k hk
      have hpowCont : ContinuousOn (fun y => (f k y) ^ p.val) K :=
        (Real.continuous_rpow_const p.pos.le).comp_continuousOn' (hcont k)
      have hpowInt : Integrable (fun y => (f k y) ^ p.val) μ := by
        have hIcompact : IntegrableOn (fun y => (f k y) ^ p.val) K volume :=
          ContinuousOn.integrableOn_compact hKcompact hpowCont
        exact (hIcompact.mono_set hSK).integrable
      have hnorm : (fun y => ‖f k y‖ ^ p.val) =ᵐ[μ] (fun y => (f k y) ^ p.val) := by
        filter_upwards [ae_restrict_mem hSmeas] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg k y hy)]
      have hNormInt : Integrable (fun y => ‖f k y‖ ^ p.val) μ :=
        hpowInt.congr hnorm.symm
      have hmem : MemLp (f k) p.q μ := by
        apply (integrable_norm_rpow_iff (hAES k) p.q_ne_zero ENNReal.ofReal_ne_top).mp
        simpa only [p.q_toReal] using hNormInt
      rw [MemLp.eLpNorm_eq_integral_rpow_norm p.q_ne_zero ENNReal.ofReal_ne_top hmem]
      apply ENNReal.ofReal_le_ofReal
      have hIeq : (∫ y, ‖f k y‖ ^ p.val ∂μ) = I k := by
        calc
          (∫ y, ‖f k y‖ ^ p.val ∂μ) = ∫ y, (f k y) ^ p.val ∂μ :=
            integral_congr_ae hnorm
          _ = I k := rfl
      simp only [p.q_toReal]
      rw [hIeq]
      exact Real.rpow_le_rpow (hI_nonneg k) (by simpa [I] using hk)
        (inv_nonneg.mpr p.pos.le)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrootUpperENN
      (Filter.Eventually.of_forall fun _ => zero_le) hle
  have hLp' : Tendsto
      (fun k : ℕ => eLpNorm (f k - fun _ => (0 : ℝ)) p.q μ) atTop (𝓝 0) := by
    have heq : (fun k : ℕ => eLpNorm (f k - fun _ => (0 : ℝ)) p.q μ) =
        fun k => eLpNorm (f k) p.q μ := by
      funext k
      congr 1
      ext y
      simp
    rw [heq]
    exact hLp
  exact tendstoInMeasure_of_tendsto_eLpNorm p.q_ne_zero hAES aestronglyMeasurable_const hLp'

private theorem dyadic_cutoff_ae_lower_bound {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} {hn : 1 ≤ n} {p : PParabolic.Exponent}
    {B : LocalBoxFrame U v z}
    {hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal))}
    (F : DyadicFillFamily hn p B hv)
    (vTilde : PParabolic.Space n × ℝ → ℝ) (η : ℝ) (hη : 0 < η)
    (happrox : ∀ y ∈ outerClosed B, |vTilde y - v y| < η / 2)
    (hmeasure : TendstoInMeasure (volume.restrict (innerOpen B))
      (fun k y => PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicCutoff F vTilde η k y)
      atTop (fun _ => 0))
    (hmono : ∀ k y, y ∈ outerOpen B → F.fill k y ≤ F.fill (k + 1) y) :
    ∀ᵐ y ∂volume.restrict (innerOpen B),
      ∃ N : ℕ, ∀ k, N ≤ k → v y - 2 * η ≤ F.fill k y := by
  let S := innerOpen B
  let μ := volume.restrict S
  obtain ⟨σ, hσmono, hσae⟩ := hmeasure.exists_seq_tendsto_ae
  have hSopen : IsOpen S := innerOpen_isOpen B
  filter_upwards [hσae, ae_restrict_mem hSopen.measurableSet] with y hyconv hyS
  have hyOuterOpen : y ∈ outerOpen B :=
    B.innerClosed_subset_outerOpen (subset_closure hyS)
  have hyOuterClosed : y ∈ outerClosed B :=
    subset_closure hyOuterOpen
  have hsmall : ∀ᶠ i : ℕ in atTop,
      PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicCutoff F vTilde η (σ i) y < η / 2 :=
    (hyconv.eventually (Iio_mem_nhds (half_pos hη)))
  obtain ⟨i₀, hi₀⟩ := (eventually_atTop.1 hsmall)
  have hfillLower : v y - 2 * η < F.fill (σ i₀) y := by
    have hcut : vTilde y - F.fill (σ i₀) y - η < η / 2 := by
      have hle := le_max_left (vTilde y - F.fill (σ i₀) y - η) 0
      exact hle.trans_lt (by
        simpa [PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicCutoff] using
          hi₀ i₀ (le_rfl))
    have happ := happrox y hyOuterClosed
    have hlow : v y - η / 2 < vTilde y := by
      have := (abs_lt.mp happ).1
      linarith
    linarith
  have hmonoSeq : Monotone (fun k : ℕ => F.fill k y) :=
    monotone_nat_of_le_succ (fun k => hmono k y hyOuterOpen)
  refine ⟨σ i₀, ?_⟩
  intro k hk
  exact hfillLower.le.trans (hmonoSeq hk)

/-- The fixed dyadic
fills converge almost everywhere to the continuous comparison input on the
selected inner slab, and the input has one raw weak supersolution gradient
there.-/
theorem isWeakSupersolutionWith_of_dyadic_fill_limit {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hU : IsOpen U) (hvcont : ContinuousOn v U)
    (hv : PParabolic.IsSuperparabolic p U (fun y => (v y : EReal)))
    (B : LocalBoxFrame U v z) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (innerOpen B) v H ∧
      ∀ᵐ y ∂volume.restrict (innerOpen B),
        Tendsto (fun k =>
          (PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicFillFamily hn p B hvcont hv).fill k y)
          atTop (𝓝 (v y)) := by
  classical
  let F := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicFillFamily hn p B hvcont hv
  let S := innerOpen B
  let K := closure S
  have hK_eq : K =
      closure (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi) ×ˢ
        Set.Icc B.innerBottomTime B.innerTopTime := by
    simp only [K, S, innerOpen]
    exact PParabolic.Equation.Internal.Comparison.comparisonBox_closure
      B.innerLo B.innerHi B.innerTimePositive
  have hKcompact : IsCompact K := by
    rw [hK_eq]
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact _ _).prod
      isCompact_Icc
  have hSmeas : MeasurableSet S := (innerOpen_isOpen B).measurableSet
  have hSK : S ⊆ K := subset_closure
  have hKouter : K ⊆ outerClosed B := by
    intro y hy
    exact subset_closure (B.innerClosed_subset_outerOpen hy)
  have hcomparison := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadic_fills_superparabolic_and_monotone
    hn p B hvcont hv
  dsimp only at hcomparison
  have hmono : ∀ k y, y ∈ outerOpen B → F.fill k y ≤ F.fill (k + 1) y :=
    hcomparison.2
  have hweakPack := PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.isWeakSupersolutionWith_of_dyadic_fills hn p B hvcont hv
  dsimp only at hweakPack
  obtain ⟨G, hG⟩ := hweakPack
  have hlowerAe : ∀ m : ℕ,
      ∀ᵐ y ∂volume.restrict S,
        ∃ N : ℕ, ∀ k, N ≤ k → v y - 2 * (1 / ((m : ℝ) + 1)) ≤ F.fill k y := by
    intro m
    let η : ℝ := 1 / ((m : ℝ) + 1)
    have hη : 0 < η := by positivity
    obtain ⟨vTilde, L, Gbound, k₀, ell₀, Kbound, k₁, C,
        hTilde, _hTildeCompact, _hL, _hsupport, happrox, _hGbound, _hSlices,
        hell₀, _hside, _hKbound, _hKsubset, _hCellEnclosure, _hC, hRate⟩ :=
      PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadic_fill_local_energy_and_convergence hn p B hU hvcont hv hη
    let cutoff : ℕ → PParabolic.Space n × ℝ → ℝ := fun k y =>
      PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicCutoff F vTilde η k y
    have hcutCont : ∀ k, ContinuousOn (cutoff k) K := by
      intro k
      have hfillCont : ContinuousOn (F.fill k) K := (F.continuous k).mono hKouter
      have htildeCont : ContinuousOn vTilde K := hTilde.continuous.continuousOn
      change ContinuousOn (fun y => max (vTilde y - F.fill k y - η) 0) K
      exact ((htildeCont.sub hfillCont).sub continuousOn_const).sup continuousOn_const
    have hcutNonneg : ∀ k y, y ∈ S → 0 ≤ cutoff k y := by
      intro k y hy
      simp [cutoff, PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded.dyadicCutoff]
    have hcutRate : ∀ k, Nat.max k₀ k₁ ≤ k →
        (∫ y in S, (cutoff k y) ^ p.val) ≤
          C * (ell₀ / ((2 ^ k : ℕ) : ℝ)) ^ p.val := by
      intro k hk
      simpa [cutoff, S, innerOpen] using hRate k hk
    have hcutMeasure := integral_rate_tendstoInMeasure
      S K p k₀ k₁ ell₀ C cutoff hKcompact hSmeas hSK hcutCont hcutNonneg hcutRate
    have hlower := dyadic_cutoff_ae_lower_bound F vTilde η hη happrox
      (by
        simpa only [cutoff] using hcutMeasure) hmono
    simpa [η] using hlower
  have hlowerAll : ∀ᵐ y ∂volume.restrict S,
      ∀ m : ℕ, ∃ N : ℕ, ∀ k, N ≤ k →
        v y - 2 * (1 / ((m : ℝ) + 1)) ≤ F.fill k y :=
    ae_all_iff.mpr hlowerAe
  have hfillUpper : ∀ k y, y ∈ S → F.fill k y ≤ v y := by
    intro k y hy
    have hyOuterOpen := B.innerClosed_subset_outerOpen (subset_closure hy)
    exact F.le_input k y (subset_closure hyOuterOpen) hyOuterOpen.2.2
  have hlimit : ∀ᵐ y ∂volume.restrict S,
      Tendsto (fun k => F.fill k y) atTop (𝓝 (v y)) := by
    filter_upwards [hlowerAll, ae_restrict_mem hSmeas] with y hyLower hyS
    have hyOuterOpen : y ∈ outerOpen B :=
      B.innerClosed_subset_outerOpen (subset_closure hyS)
    have hyUpperClosed : y ∈ outerClosed B := subset_closure hyOuterOpen
    have hupper : ∀ k, F.fill k y ≤ v y := fun k =>
      F.le_input k y hyUpperClosed hyOuterOpen.2.2
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      let δ := v y - a
      have hδ : 0 < δ := sub_pos.mpr ha
      obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
      have hmcast : 2 / δ < (m : ℝ) := by exact_mod_cast hm
      have hmprod' : 2 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hmcast
      have hmprod : 2 < δ * (m : ℝ) := by
        calc
          2 < (m : ℝ) * δ := hmprod'
          _ = δ * (m : ℝ) := mul_comm _ _
      have hden : 0 < (m : ℝ) + 1 := by positivity
      have htol : 2 * (1 / ((m : ℝ) + 1)) < δ := by
        rw [show 2 * (1 / ((m : ℝ) + 1)) = 2 / ((m : ℝ) + 1) by ring]
        apply (div_lt_iff₀ hden).2
        nlinarith
      obtain ⟨N, hN⟩ := hyLower m
      apply eventually_atTop.2
      refine ⟨N, ?_⟩
      intro k hk
      have hlow := hN k hk
      dsimp [δ] at htol
      exact lt_of_lt_of_le (by linarith) hlow
    · intro b hb
      exact Filter.Eventually.of_forall fun k => lt_of_le_of_lt (hupper k) hb
  have hopen : IsOpen S := innerOpen_isOpen B
  have hShiftedWeak : ∀ k,
      PParabolic.IsWeakSupersolutionWith p S
        (fun y => F.fill k y - B.lowerBound) (G k) := by
    intro k
    have hGk : PParabolic.IsWeakSupersolutionWith p
        (PParabolic.spaceTimeCylinder
          (PParabolic.Analysis.Comparison.spatialBox B.outerLo B.outerHi)
          B.bottomTime B.topTime) (F.fill k) (G k) := by
      have hGcomp : PParabolic.IsWeakSupersolutionWith p
          (PParabolic.Analysis.Comparison.comparisonBox B.outerLo B.outerHi
            B.bottomTime B.topTime) (F.fill k) (G k) := by
        simpa [F, outerOpen] using hG k
      simpa only [PParabolic.spaceTimeCylinder, PParabolic.Analysis.Comparison.comparisonBox_eq_prod_Ioo] using hGcomp
    have hshifted := PParabolic.IsWeakSupersolutionWith.add_const hGk (-B.lowerBound)
    have hshiftedOuter : PParabolic.IsWeakSupersolutionWith p
        (outerOpen B)
        (fun y => F.fill k y - B.lowerBound) (G k) := by
      simpa only [← PParabolic.Analysis.Comparison.comparisonBox_eq_prod_Ioo, PParabolic.spaceTimeCylinder,
        outerOpen, sub_eq_add_neg] using hshifted
    apply PParabolic.IsWeakSupersolutionWith.restrict
      (V := S) (U := outerOpen B)
      (fun y hy => B.innerClosed_subset_outerOpen (subset_closure hy)) hshiftedOuter
  have hshiftedBounds : ∀ k, ∀ᵐ y ∂volume.restrict S,
      0 ≤ F.fill k y - B.lowerBound ∧
        F.fill k y - B.lowerBound ≤ B.upperBound - B.lowerBound := by
    intro k
    apply (ae_restrict_iff' hSmeas).2
    filter_upwards [] with y hy
    have hyOuterClosed := subset_closure
      (B.innerClosed_subset_outerOpen (subset_closure hy))
    exact ⟨by linarith [F.lower_bound k y hyOuterClosed],
      by linarith [F.upper_bound k y hyOuterClosed]⟩
  have hshiftedLimit : ∀ᵐ y ∂volume.restrict S,
      Tendsto (fun k => F.fill k y - B.lowerBound) atTop
        (𝓝 (v y - B.lowerBound)) := by
    filter_upwards [hlimit] with y hy
    have hconstant : Tendsto (fun _ : ℕ => -B.lowerBound) atTop (𝓝 (-B.lowerBound)) :=
      tendsto_const_nhds
    simpa [sub_eq_add_neg] using hy.add hconstant
  obtain ⟨H, hH, _hExtra⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_supersolution_limit_source_general
      hn p S hopen (B.upperBound - B.lowerBound)
      (fun k y => F.fill k y - B.lowerBound) G (fun y => v y - B.lowerBound)
      hShiftedWeak hshiftedBounds hshiftedLimit
  have hHcylinder : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.spaceTimeCylinder
        (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi)
        B.innerBottomTime B.innerTopTime) (fun y => v y - B.lowerBound) H := by
    change PParabolic.IsWeakSupersolutionWith p (innerOpen B)
      (fun y => v y - B.lowerBound) H at hH
    change PParabolic.IsWeakSupersolutionWith p
      (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi ×ˢ
        Set.Ioo B.innerBottomTime B.innerTopTime) (fun y => v y - B.lowerBound) H
    rw [← PParabolic.Analysis.Comparison.comparisonBox_eq_prod_Ioo]
    exact hH
  have hVweak : PParabolic.IsWeakSupersolutionWith p S v H := by
    have hback := PParabolic.IsWeakSupersolutionWith.add_const hHcylinder B.lowerBound
    change PParabolic.IsWeakSupersolutionWith p
      (PParabolic.Analysis.Comparison.spatialBox B.innerLo B.innerHi ×ˢ
        Set.Ioo B.innerBottomTime B.innerTopTime)
      (fun y => (v y - B.lowerBound) + B.lowerBound) H at hback
    change PParabolic.IsWeakSupersolutionWith p
      (PParabolic.Analysis.Comparison.comparisonBox B.innerLo B.innerHi
        B.innerBottomTime B.innerTopTime) v H
    rw [PParabolic.Analysis.Comparison.comparisonBox_eq_prod_Ioo]
    simpa [sub_eq_add_neg, add_assoc] using hback
  exact ⟨H, hVweak, by simpa only [F] using hlimit⟩

end PParabolic.Internal.TierD.IsWeakSupersolutionOfLocallyBounded
