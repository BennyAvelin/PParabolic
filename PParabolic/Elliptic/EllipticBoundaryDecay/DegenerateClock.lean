/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.EllipticBoundaryDecay.Foundation
import PParabolic.Regularity.Degenerate.InitialTraceQuarterExpansion
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

/-! # Elliptic boundary decay: degenerate receiver and clock. -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Comparison

/-- A spacetime L∞ bound gives strong-Lp differentiation at almost every time. -/
private theorem ae_elliptic_good_time_of_memLp_top {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (r d : ℝ) (V : PParabolic.Space n × ℝ → ℝ)
    (_hr : 0 < r) (hd : 0 < d)
    (hbound : MemLp V ∞ (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioo 0 d))) :
    ∀ᵐ τ ∂volume.restrict (Ioo (d/4) d), PParabolic.Elliptic.Internal.Comparison.IsEllipticGoodTime p x0 r V τ := by
  have hgoodQ : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < r →
      ∀ᵐ τ ∂volume.restrict (Ioo (d/4) d),
        MemLp (fun x => V (x,τ)) p.q (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 q)) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
          ∫⁻ t in Ioo (τ-h) (τ+h), ∫⁻ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 q,
            ENNReal.ofReal (|V (x,t)-V (x,τ)|^p.val))
          (𝓝[>] 0) (𝓝 0) := by
    intro q hq hqr
    let B := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 q
    let I := Ioo (0:ℝ) d
    let μ := volume.restrict B
    let ν := volume.restrict I
    have hBsub : B ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r := by
      intro x hx
      exact lt_of_lt_of_le hx hqr.le
    have hprodsub : B ×ˢ I ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ I := Set.prod_mono hBsub Subset.rfl
    have htop : MemLp V ∞ (volume.restrict (B ×ˢ I)) :=
      hbound.mono_measure (Measure.restrict_mono hprodsub le_rfl)
    have htopprod : MemLp V ∞ (μ.prod ν) := by
      simpa only [μ, ν, B, Measure.prod_restrict, ← Measure.volume_eq_prod] using htop
    let : IsFiniteMeasure μ :=
      isFiniteMeasure_restrict.mpr (PParabolic.Elliptic.Internal.Comparison.centeredBall_isBounded x0 q).measure_lt_top.ne
    let : IsFiniteMeasure ν :=
      isFiniteMeasure_restrict.mpr (Metric.isBounded_Ioo 0 d).measure_lt_top.ne
    let : Fact (p.q ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
    let : MeasureTheory.IsSeparable μ := by infer_instance
    have hqprod : MemLp V p.q (μ.prod ν) := htopprod.mono_exponent le_top
    have hgood := PParabolic.Regularity.Internal.LocalEnergy.Hot.ae_strong_time_average_on_product μ p 0 d V hqprod
    have htime : Ioo (d/4) d ⊆ Ioo 0 d := by
      intro t ht
      constructor <;> linarith [ht.1,ht.2,hd]
    have hgood' := ae_restrict_of_ae_restrict_of_subset htime hgood
    simpa only [μ, B] using hgood'
  have hgoodRat : ∀ᵐ τ ∂volume.restrict (Ioo (d/4) d),
      ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < r →
        MemLp (fun x => V (x,τ)) p.q (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 q)) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
          ∫⁻ t in Ioo (τ-h) (τ+h), ∫⁻ x in PParabolic.Elliptic.Internal.Comparison.centeredBall x0 q,
            ENNReal.ofReal (|V (x,t)-V (x,τ)|^p.val))
          (𝓝[>] 0) (𝓝 0) := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < r
    · exact (hgoodQ q hq.1 hq.2).mono (fun _ h _ _ => h)
    · exact ae_of_all _ (fun _ hqpos hqr => (hq ⟨hqpos,hqr⟩).elim)
  filter_upwards [hgoodRat] with τ hτ
  intro ρ hρ hρr
  obtain ⟨q,hρq,hqr⟩ := exists_rat_btwn hρr
  have hqpos : 0 < (q : ℝ) := lt_trans hρ hρq
  obtain ⟨hslice,havg⟩ := hτ q hqpos hqr
  have hsub : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 q := by
    intro x hx
    exact lt_of_lt_of_le hx hρq.le
  refine ⟨hslice.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds havg
  · intro h
    exact bot_le
  · intro h
    apply mul_le_mul_right
    apply lintegral_mono
    intro t
    exact lintegral_mono_set hsub

private theorem half_rpow_identity {M q : ℝ} (hM : 0 < M) :
    (M/2)^q = M^q * 2^(-q) := by
  rw [Real.div_rpow hM.le (by norm_num : 0 ≤ (2:ℝ)) q]
  rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)) q]

private theorem exists_elliptic_degenerate_quarter_receiver {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (ν : ℝ) (hν : 0 < ν) :
    ∃ T μ : ℝ, 2 ≤ T ∧ 0 < μ ∧
    ∀ (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
      (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n),
      PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G →
      ∀ r : ℝ, 0 < r → r < r0 → 0 < PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r →
        ∃ M : ℝ, (M : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧
        let N := M/2
        let R := r/12
        let d := T*N^(2-p.val)*R^p.val
        PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (4*R) ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ∧
        ENNReal.ofReal (ν/2)*volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R) ≤
          volume {x | x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R ∧ N < PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)} ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (2*R) ×ˢ Ioo (d/4) d),
          μ*N ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M z) := by
  let α : ℝ := min (ν/2) (1/2)
  have hα : α ∈ Ioo 0 1 := by
    constructor
    · dsimp [α]
      exact lt_min (by positivity) (by norm_num)
    · dsimp [α]
      have hαle := min_le_right (ν/2) (1/2)
      linarith
  obtain ⟨T, μ, hT, hμ, hquarter⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_initial_trace_quarter_expansion hn p hp α hα
  refine ⟨T, μ, hT, hμ, ?_⟩
  intro D x0 r0 F w G hdata r hr hrr hMpositiveE
  obtain ⟨M, hMmax, _hMnon⟩ := PParabolic.Elliptic.Internal.Comparison.exists_real_boundaryMaximum_from_source
    hn p ν hν D x0 r0 F w G hdata r hr hrr
  have hMext := hMpositiveE
  rw [← hMmax] at hMext
  have hM : 0 < M := by exact_mod_cast hMext
  let N : ℝ := M/2
  let R : ℝ := r/12
  let d : ℝ := T*N^(2-p.val)*R^p.val
  have hN : 0 < N := by dsimp [N]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hRlt : R < r := by dsimp [R]; nlinarith [hr]
  have h4Rlt : 4*R < r := by dsimp [R]; nlinarith [hr]
  have hd : 0 < d := by
    dsimp [d]
    exact mul_pos (mul_pos (by linarith only [hT])
      (Real.rpow_pos_of_pos hN _)) (Real.rpow_pos_of_pos hR _)
  have hpfull : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp
  have hStage3 :
      (∃ M₁ : ℝ, (M₁ : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧
        let V := PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M₁
        (M₁ = 0 → PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/12) = 0) ∧
        PParabolic.IsWeakSupersolutionWith p (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0)
          V (fun z => -D.indicator G z.1) ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0), 0 ≤ V z) ∧
        (∀ T : ℝ, 0 < T → MemLp V ∞ (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioo 0 T))) ∧
        (∃ v : ℝ → Lp ℝ 2 (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)), Continuous v ∧
          ∀ t, (v t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)] (fun x => V (x,t))) ∧
        (∀ x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12) \ D, V (x,0) = M₁) ∧
        ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12)) ≤
          volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12) \ D)) ∧
      (∀ S : ℝ, ∀ hS : 0 < S,
        ∃ M₂ : ℝ, (M₂ : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
          (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) 0 S
          (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M₂) (fun z => -D.indicator G z.1) ∧
        ∀ ρ : ℝ, 0 < ρ → ρ < r →
          MemLp (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M₂ (x,0)) 2
            (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)) ∧
          Tendsto (fun t => eLpNorm
            (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M₂ (x,t) -
              PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M₂ (x,0)) 2
            (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)))
            (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 S) (𝓝 0)) := by
    refine ⟨PParabolic.Elliptic.Internal.Comparison.elliptic_boundary_affine_energy_step hn p hpfull ν hν D x0 r0 F w G hdata r hr hrr, ?_⟩
    intro S hS
    exact PParabolic.Elliptic.Internal.Comparison.elliptic_boundary_source_energy_paths hn p hpfull ν hν D x0 r0 F w G hdata
      r hr hrr (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) S hS
  rcases hStage3.1 with ⟨M₁, hM₁max, hAffine⟩
  have hM₁ : M₁ = M := by exact_mod_cast hM₁max.trans hMmax.symm
  subst M₁
  rcases hAffine with ⟨_, hVraw, hVnon, hVbound, _, _, _⟩
  rcases hStage3.2 d hd with ⟨M₂, hM₂max, hSourcePaths, htrace⟩
  have hM₂ : M₂ = M := by exact_mod_cast hM₂max.trans hMmax.symm
  subst M₂
  have h4Rsub : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (4*R) ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r := by
    intro x hx
    exact lt_of_lt_of_le hx h4Rlt.le
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioo 0 d
  have hUopen : IsOpen U := (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).prod isOpen_Ioo
  have hUdomain : U ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0 := by
    intro z hz
    exact ⟨hz.1, hz.2.1⟩
  have hUcontain : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (4*R) ×ˢ Ioo 0 d ⊆ U := by
    intro z hz
    exact ⟨lt_of_lt_of_le hz.1 h4Rlt.le, hz.2⟩
  have hVrawU : PParabolic.IsWeakSupersolutionWith p U
      (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M) (fun z => -D.indicator G z.1) :=
    PParabolic.IsWeakSupersolutionWith.restrict_open hVraw hUdomain hUopen
  have hVnonU : ∀ᵐ z ∂volume.restrict U,
      0 ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M z :=
    ae_mono (Measure.restrict_mono hUdomain le_rfl) hVnon
  have hVboundU : MemLp (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M) ∞
      (volume.restrict U) := by
    simpa only [U] using hVbound d hd
  have hpathsSmall : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (4*R)) 0 d
      (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M) (fun z => -D.indicator G z.1) := by
    intro A hA hAb hAc hAsub a c ha hac hcd
    exact hSourcePaths A hA hAb hAc
      (hAsub.trans h4Rsub) a c ha hac hcd
  have htraceSmall : ∀ ρ : ℝ, 0 < ρ → ρ < 4*R →
      MemLp (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) 2
        (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)) ∧
      Tendsto (fun t => eLpNorm
        (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t) -
          PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) 2
        (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 d) (𝓝 0) := by
    intro ρ hρ hρ4
    exact htrace ρ hρ (lt_trans hρ4 h4Rlt)
  rcases hdata with ⟨_,_,_,_,_,hdens,_,_,_,_⟩
  have hdensity := hdens R hR ((lt_trans hRlt hrr).le)
  have hhalfcoef : ENNReal.ofReal (ν/2) ≤ ENNReal.ofReal ν :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hdensityHalf : ENNReal.ofReal (ν/2)*volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R) ≤
      volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D) := by
    calc
      _ ≤ ENNReal.ofReal ν*volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R) :=
        mul_le_mul_of_nonneg_right hhalfcoef bot_le
      _ ≤ _ := hdensity
  have hαleν : α ≤ ν := by
    dsimp [α]
    exact (min_le_left _ _).trans (by linarith)
  have hαcoef : ENNReal.ofReal α ≤ ENNReal.ofReal ν :=
    ENNReal.ofReal_le_ofReal hαleν
  have hExtDonor : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D ⊆
      {x | x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R ∧ N < PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)} := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    have hV0 : PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0) = M := by
      simp [PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution, hx.2]
    rw [hV0]
    have hNM : N < M := by dsimp [N]; linarith
    exact hNM
  have hdonorAlpha : ENNReal.ofReal α*volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R) ≤
      volume {x | x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R ∧ N < PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)} := by
    calc
      _ ≤ ENNReal.ofReal ν*volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R) :=
        mul_le_mul_of_nonneg_right hαcoef bot_le
      _ ≤ volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D) := hdensity
      _ ≤ _ := measure_mono hExtDonor
  have hdonorHalf : ENNReal.ofReal (ν/2)*volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R) ≤
      volume {x | x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R ∧ N < PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)} := by
    calc
      _ ≤ ENNReal.ofReal ν*volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R) :=
        mul_le_mul_of_nonneg_right hhalfcoef bot_le
      _ ≤ volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D) := hdensity
      _ ≤ _ := measure_mono hExtDonor
  have hUcontain' : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (4*R) ×ˢ Ioo 0 (0 + T*N^(2-p.val)*R^p.val) ⊆ U := by
    simpa only [d, zero_add] using hUcontain
  have hpathsSmall' : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      {x | PParabolic.spatialLength (x-x0) < 4*R} 0 (0 + T*N^(2-p.val)*R^p.val)
      (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M) (fun z => -D.indicator G z.1) := by
    simpa only [PParabolic.Elliptic.Internal.Comparison.centeredBall, d, zero_add] using hpathsSmall
  have htraceSmall' : ∀ ρ : ℝ, 0 < ρ → ρ < 4*R →
      MemLp (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) 2
        (volume.restrict {x | PParabolic.spatialLength (x-x0) < ρ}) ∧
      Tendsto (fun t => eLpNorm
        (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t) -
          PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) 2
        (volume.restrict {x | PParabolic.spatialLength (x-x0) < ρ}))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 (0 + T*N^(2-p.val)*R^p.val)) (𝓝 0) := by
    simpa only [PParabolic.Elliptic.Internal.Comparison.centeredBall, d, zero_add] using htraceSmall
  have hreceiver0 := hquarter N R 0 x0 hN hR U hUopen hUcontain'
    (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M) (fun z => -D.indicator G z.1)
    (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0))
    hVrawU hVnonU hVboundU hpathsSmall' htraceSmall' hdonorAlpha
  refine ⟨M, hMmax, h4Rsub, hdonorHalf, ?_⟩
  simpa only [PParabolic.Elliptic.Internal.Comparison.centeredBall, zero_add, add_zero] using hreceiver0


theorem _root_.PParabolic.Elliptic.Internal.Comparison.exists_elliptic_degenerate_positivity_clock {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (ν : ℝ) (hν : 0 < ν) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n) (r0 F : ℝ)
      (w : PParabolic.Space n → ℝ) (G : PParabolic.Space n → PParabolic.HilbertVec n),
      PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 F w G →
      ∀ r : ℝ, 0 < r → r < r0 → 0 < PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r →
        ∃ M : ℝ, (M : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧
        ∃ τ : ℝ, PParabolic.Elliptic.Internal.Comparison.IsEllipticGoodTime p x0 r (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M) τ ∧ 0 < τ ∧ τ ≤ a * M^(2-p.val) * r^p.val ∧
          (∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12)),
            b * M ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,τ)) := by
  let α : ℝ := min (ν/2) (1/2)
  have hα : α ∈ Ioo 0 1 := by
    constructor
    · dsimp [α]
      exact lt_min (by positivity) (by norm_num)
    · dsimp [α]
      have hαle := min_le_right (ν/2) (1/2)
      linarith
  obtain ⟨T, μ, hT, hμ, hquarter⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_initial_trace_quarter_expansion hn p hp α hα
  refine ⟨T * 2^(p.val-2) * 12^(-p.val), μ/2, ?_, ?_, ?_⟩
  · positivity
  · linarith
  · intro D x0 r0 F w G hdata r hr hrr hMpositiveE
    obtain ⟨M, hMmax, _hMnon⟩ := PParabolic.Elliptic.Internal.Comparison.exists_real_boundaryMaximum_from_source
      hn p ν hν D x0 r0 F w G hdata r hr hrr
    have hMext := hMpositiveE
    rw [← hMmax] at hMext
    have hM : 0 < M := by exact_mod_cast hMext
    let N : ℝ := M/2
    let R : ℝ := r/12
    let d : ℝ := T*N^(2-p.val)*R^p.val
    have hN : 0 < N := by dsimp [N]; positivity
    have hR : 0 < R := by dsimp [R]; positivity
    have h4Rlt : 4*R < r := by dsimp [R]; nlinarith [hr]
    have hd : 0 < d := by
      dsimp [d]
      exact mul_pos (mul_pos (by linarith only [hT])
        (Real.rpow_pos_of_pos hN _)) (Real.rpow_pos_of_pos hR _)
    have hpfull : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inr hp
    have hStage3 :
        (∃ M₁ : ℝ, (M₁ : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧
          let V := PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M₁
          (M₁ = 0 → PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w (r/12) = 0) ∧
          PParabolic.IsWeakSupersolutionWith p (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0)
            V (fun z => -D.indicator G z.1) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0), 0 ≤ V z) ∧
          (∀ T : ℝ, 0 < T → MemLp V ∞ (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioo 0 T))) ∧
          (∃ v : ℝ → Lp ℝ 2 (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)), Continuous v ∧
            ∀ t, (v t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r)] (fun x => V (x,t))) ∧
          (∀ x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12) \ D, V (x,0) = M₁) ∧
          ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12)) ≤
            volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (r/12) \ D)) ∧
        (∀ S : ℝ, ∀ hS : 0 < S,
          ∃ M₂ : ℝ, (M₂ : EReal) = PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 w r ∧
          PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
            (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r) 0 S
            (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M₂) (fun z => -D.indicator G z.1) ∧
          ∀ ρ : ℝ, 0 < ρ → ρ < r →
            MemLp (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M₂ (x,0)) 2
              (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)) ∧
            Tendsto (fun t => eLpNorm
              (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M₂ (x,t) -
                PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M₂ (x,0)) 2
              (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)))
              (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 S) (𝓝 0)) := by
      refine ⟨PParabolic.Elliptic.Internal.Comparison.elliptic_boundary_affine_energy_step hn p hpfull ν hν D x0 r0 F w G hdata r hr hrr, ?_⟩
      intro S hS
      exact PParabolic.Elliptic.Internal.Comparison.elliptic_boundary_source_energy_paths hn p hpfull ν hν D x0 r0 F w G hdata
        r hr hrr (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) S hS
    rcases hStage3.1 with ⟨M₁, hM₁max, hAffine⟩
    have hM₁ : M₁ = M := by exact_mod_cast hM₁max.trans hMmax.symm
    subst M₁
    rcases hAffine with ⟨_, hVraw, hVnon, hVbound, _, _, _⟩
    rcases hStage3.2 d hd with ⟨M₂, hM₂max, hSourcePaths, htrace⟩
    have hM₂ : M₂ = M := by exact_mod_cast hM₂max.trans hMmax.symm
    subst M₂
    have h4Rsub : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (4*R) ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r := by
      intro x hx
      exact lt_of_lt_of_le hx h4Rlt.le
    let U : Set (PParabolic.Space n × ℝ) := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioo 0 d
    have hUopen : IsOpen U := (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 r).prod isOpen_Ioo
    have hUdomain : U ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r ×ˢ Ioi 0 := by
      intro z hz
      exact ⟨hz.1, hz.2.1⟩
    have hUcontain : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (4*R) ×ˢ Ioo 0 d ⊆ U := by
      intro z hz
      exact ⟨lt_of_lt_of_le hz.1 h4Rlt.le, hz.2⟩
    have hVrawU : PParabolic.IsWeakSupersolutionWith p U
        (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M) (fun z => -D.indicator G z.1) :=
      PParabolic.IsWeakSupersolutionWith.restrict_open hVraw hUdomain hUopen
    have hVnonU : ∀ᵐ z ∂volume.restrict U,
        0 ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M z :=
      ae_mono (Measure.restrict_mono hUdomain le_rfl) hVnon
    have hVboundU : MemLp (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M) ∞
        (volume.restrict U) := by
      simpa only [U] using hVbound d hd
    have hpathsSmall : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (4*R)) 0 d
        (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M) (fun z => -D.indicator G z.1) := by
      intro A hA hAb hAc hAsub a c ha hac hcd
      exact hSourcePaths A hA hAb hAc (hAsub.trans h4Rsub) a c ha hac hcd
    have htraceSmall : ∀ ρ : ℝ, 0 < ρ → ρ < 4*R →
        MemLp (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) 2
          (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)) ∧
        Tendsto (fun t => eLpNorm
          (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t) -
            PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) 2
          (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 d) (𝓝 0) := by
      intro ρ hρ hρ4
      exact htrace ρ hρ (lt_trans hρ4 h4Rlt)
    have hquarterInput := hquarter N R 0 x0 hN hR
    have hUcontain' : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (4*R) ×ˢ Ioo 0 (0 + T*N^(2-p.val)*R^p.val) ⊆ U := by
      have hUcontain : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (4*R) ×ˢ Ioo 0 d ⊆ U := by
        intro z hz
        exact ⟨lt_of_lt_of_le hz.1 h4Rlt.le, hz.2⟩
      simpa only [d, zero_add] using hUcontain
    have hpathsSmall' : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        {x | PParabolic.spatialLength (x-x0) < 4*R} 0 (0 + T*N^(2-p.val)*R^p.val)
        (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M) (fun z => -D.indicator G z.1) := by
      simpa only [PParabolic.Elliptic.Internal.Comparison.centeredBall, d, zero_add] using hpathsSmall
    have htraceSmall' : ∀ ρ : ℝ, 0 < ρ → ρ < 4*R →
        MemLp (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) 2
          (volume.restrict {x | PParabolic.spatialLength (x-x0) < ρ}) ∧
        Tendsto (fun t => eLpNorm
          (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,t) -
            PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)) 2
          (volume.restrict {x | PParabolic.spatialLength (x-x0) < ρ}))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 (0 + T*N^(2-p.val)*R^p.val)) (𝓝 0) := by
      simpa only [PParabolic.Elliptic.Internal.Comparison.centeredBall, d, zero_add] using htraceSmall
    have hreceiver := hquarter N R 0 x0 hN hR U hUopen hUcontain'
      (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M) (fun z => -D.indicator G z.1)
      (fun x => PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0))
      hVrawU hVnonU hVboundU hpathsSmall' htraceSmall' (by
        rcases hdata with ⟨_,_,_,_,_,hdens,_,_,_,_⟩
        have hRr0 : R ≤ r0 := by dsimp [R]; linarith [hr, hrr]
        have hdensity := hdens R hR hRr0
        have hαleν : α ≤ ν := by
          dsimp [α]
          exact (min_le_left _ _).trans (by linarith)
        have hαcoef : ENNReal.ofReal α ≤ ENNReal.ofReal ν :=
          ENNReal.ofReal_le_ofReal hαleν
        have hExtDonor : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D ⊆
            {x | x ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R ∧ N <
              PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0)} := by
          intro x hx
          refine ⟨hx.1, ?_⟩
          have hV0 : PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,0) = M := by
            simp [PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution, hx.2]
          rw [hV0]
          have hNM : N < M := by dsimp [N]; linarith
          exact hNM
        calc
          _ ≤ ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R) :=
            mul_le_mul_of_nonneg_right hαcoef bot_le
          _ ≤ volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R \ D) := hdensity
          _ ≤ _ := measure_mono hExtDonor)
    have hGoodAE := Wiener.Comparison.ae_elliptic_good_time_of_memLp_top p x0 r d
      (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M) hr hd (hVbound d hd)
    let B := PParabolic.Elliptic.Internal.Comparison.centeredBall x0 (2*R)
    let J := Ioo (d/4) d
    let μx := volume.restrict B
    let μt := volume.restrict J
    have hreceiver' : ∀ᵐ z ∂volume.restrict (B ×ˢ J),
        μ*N ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M z := by
      simpa only [B, J, PParabolic.Elliptic.Internal.Comparison.centeredBall, zero_add, add_zero] using hreceiver
    have hreceiverProd : ∀ᵐ z ∂(μx.prod μt),
        μ*N ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M z := by
      simpa only [μx, μt, Measure.prod_restrict, ← Measure.volume_eq_prod] using hreceiver'
    have hμN : μ*N = (μ/2)*M := by dsimp [N]; ring
    have hreceiverSections := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μt) (ν := μx)).quasiMeasurePreserving.ae hreceiverProd)
    have hBsub : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R ⊆ B := by
      intro x hx
      change PParabolic.spatialLength (x-x0) < R at hx
      change PParabolic.spatialLength (x-x0) < 2*R
      exact lt_of_lt_of_le hx (by linarith [hR])
    have hreceiverTime : ∀ᵐ τ ∂μt, ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R),
        (μ/2)*M ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,τ) := by
      filter_upwards [hreceiverSections] with τ hτ
      have hτ' := ae_mono (Measure.restrict_mono hBsub le_rfl) hτ
      have hτ'' : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R),
          μ*N ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M ((τ,x).swap) := hτ'
      have hτ''' : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R),
          μ*N ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,τ) := by
        filter_upwards [hτ''] with x hx
        simpa only [Prod.swap] using hx
      simpa only [hμN] using hτ'''
    have htime : ∀ᵐ τ ∂μt,
        PParabolic.Elliptic.Internal.Comparison.IsEllipticGoodTime p x0 r (PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M) τ ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 R),
          (μ/2)*M ≤ PParabolic.Elliptic.Internal.Comparison.ellipticAffineSupersolution D w F M (x,τ)) :=
      hGoodAE.and hreceiverTime
    have hJne : volume J ≠ 0 := by
      change volume (Ioo (d/4) d) ≠ 0
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by nlinarith [hd])).ne'
    obtain ⟨τ, hτJ, hτprops⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hJne htime
    have ha : 0 < T * 2^(p.val-2) * 12^(-p.val) := by positivity
    have hdscale : d = (T * 2^(p.val-2) * 12^(-p.val)) * M^(2-p.val) * r^p.val := by
      dsimp [d, N, R]
      rw [Wiener.Comparison.half_rpow_identity hM, Real.div_rpow hr.le (by norm_num : 0 ≤ (12:ℝ)) p.val]
      rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : 0 ≤ (12:ℝ)) p.val]
      ring
    have hτbound : τ ≤ (T * 2^(p.val-2) * 12^(-p.val)) * M^(2-p.val) * r^p.val := by
      exact le_trans hτJ.2.le (by rw [← hdscale])
    refine ⟨M, hMmax, τ, hτprops.1, ?_, hτbound, hτprops.2⟩
    · exact lt_trans (by nlinarith [hd]) hτJ.1


end Wiener.Comparison
end
