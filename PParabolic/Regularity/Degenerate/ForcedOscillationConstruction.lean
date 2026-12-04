/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.BoundedEnergyHarnack
public import PParabolic.Regularity.Degenerate.RecenteredForcedHarnackData
public import PParabolic.Regularity.Degenerate.ForcedOscillationPersistence
import PParabolic.Regularity.Degenerate.ForcedOscillationFixedTop
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.WeakCutoff
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

/-! This construction combines bounded-energy Harnack estimates with affine
forcing and persistence to obtain the degenerate oscillation bounds. -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal


namespace Wiener.LocalEnergy.Weak

/-- One structural Harnack tuple supplies both affine alternatives before any data are introduced. -/
private theorem exists_degenerate_harnack_stage {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C1 C2 K cf θ ε c0 c1 c2 : ℝ,
      0 < C1 ∧ 0 < C2 ∧ 1 < K ∧ 0 < cf ∧ θ ∈ Ioo 0 1 ∧
      ε ∈ Ioo 0 1 ∧ 0 < c0 ∧ 0 < c1 ∧ 0 < c2 ∧
      c0=(4*C2)⁻¹ ∧ ε<c0 ∧ θ=1-ε/2 ∧
      (C1/K)^(1/(p.val-2)) ≤ 1/4 ∧ K ≥ c2+2 ∧
      cf*K ≤ 1 ∧ cf*K ≤ ε/2 ∧ κ*ε^(2-p.val)*(4:ℝ)^p.val ≥ K+c2 ∧
    ∀ (x0 : PParabolic.Space n) (R ω s m M F : ℝ),
      0 < R → 0 < ω → M-m=ω → 0 ≤ F →
      let H := K*ω^(2-p.val)*R^p.val
      let B := {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 8*R}
      let Q := B ×ˢ Ioo s (s+H)
      ∀ (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B s (s+H) u G →
        AEStronglyMeasurable f (volume.restrict Q) →
        (∀ᵐ z ∂volume.restrict Q, |f z| ≤ F) →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict Q) ∧
          Integrable (fun z => f z*φ.val z) (volume.restrict Q) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict Q) =
            ∫ z, f z*φ.val z ∂volume.restrict Q) →
        (∀ᵐ z ∂volume.restrict Q, m ≤ u z ∧ u z ≤ M) →
        F*R^p.val ≤ cf*ω^(p.val-1) →
        (∀ ρ : ℝ, 0 < ρ → ρ < 8*R →
          MemLp (fun x => u (x,s)) 2
            (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < ρ}) ∧
          Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
            ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => u (x,t)-u (x,s)) 2
              (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < ρ}))
              (𝓝[>] 0) (𝓝 0)) →
        ∃ (v W : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          ((v=(fun z => u z-m+F*(z.2-s)) ∧ J=G) ∨
            (v=(fun z => M-u z+F*(z.2-s)) ∧ J=(fun z => -G z))) ∧
          PParabolic.IsWeakSupersolutionWith p Q v J ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B s (s+H) v J ∧
          (∀ᵐ z ∂volume.restrict Q,0 ≤ v z ∧ v z ≤ 2*ω) ∧
          W =ᵐ[volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R) ×ˢ Ioo s (s+H))]
            (fun z => v (x0+z.1,z.2)) ∧
          (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R) ×ˢ Ioo s (s+H)) W
              (fun z => J (x0+z.1,z.2)) ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R) ×ˢ Ioo s (s+H)),0 ≤ W z) ∧
            MemLp W ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R) ×ˢ Ioo s (s+H))) ∧
            PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
              (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R)) s (s+H) W (fun z => J (x0+z.1,z.2)) ∧
            ∀ r : ℝ,0 < r → r < 8*R → ∀ t ∈ Ioo s (s+H),
              MemLp (fun x => W (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r)) ∧
              Tendsto (fun a => eLpNorm (fun x => W (x,a)-W (x,t)) 2
                (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r))) (𝓝[Ioo s (s+H)] t) (𝓝 0)) ∧
          let A0 := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ *
            ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R,v (x,s)
          let τ := min H (C1*R^p.val*A0^(2-p.val))
          ω/2 ≤ A0 ∧ A0 ≤ 2*ω ∧
          c1*ω^(2-p.val)*R^p.val ≤ τ ∧ τ ≤ c2*ω^(2-p.val)*R^p.val ∧
          (∀ᵐ z ∂volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (4*R) ×ˢ Ioo (s+τ/2) (s+τ)),c0*ω ≤ W z) := by
  obtain ⟨Mc,Hh,ϑ,C1,C2,_hMc,_hHh,_hϑ,_hC1eq,_hC2eq,hC1,hC2,_hinterior,hinitial⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_bounded_energy_harnack_construction n hn p hp
  obtain ⟨K,cf,θ,ε,c0,c1,c2,hK,hcf,hθ,hε,hc0,hc1,hc2,hc0eq,hεc0,hθeq,
    hcorrection,hKc2,hcfK,hcfKε,hκclock,hc1eq,hc2eq⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_scalar_choices_with_clock_formulas hp C1 C2 κ hC1 hC2 hκ
  refine ⟨C1,C2,K,cf,θ,ε,c0,c1,c2,hC1,hC2,hK,hcf,hθ,hε,hc0,hc1,hc2,
    hc0eq,hεc0,hθeq,hcorrection,hKc2,hcfK,hcfKε,hκclock,?_⟩
  intro x0 R ω s m M F hR hω hgap hF
  dsimp only
  intro u f G hE hfm hf hEq hbounds hsmall hgood
  let H := K*ω^(2-p.val)*R^p.val
  have hK0 : 0 < K := zero_lt_one.trans hK
  have hH : 0 < H := by dsimp only [H]; positivity
  have hbball (r : ℝ) : Bornology.IsBounded (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r) := by
    simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,PParabolic.FunctionSpaces.Internal.poincareBall,PParabolic.Analysis.spatialLength_eq_norm] using PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 r
  have hfullminus : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+H)
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) G := by
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_timeAffine (hE := hE) (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x0 (8*R)) (hbball (8*R)) (-m) F s))) _ EventuallyEq.rfl)
    exact Eventually.of_forall fun z => by dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift]; ring
  have hfullplus : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+H)
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (fun z => -G z) := by
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_timeAffine (hE := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hE))) (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x0 (8*R)) (hbball (8*R)) M F s))) _ EventuallyEq.rfl)
    exact Eventually.of_forall fun z => by dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement]; ring
  have hraw := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_raw_supersolutions hH hE m M F hf hEq
  have hforced := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_forced_equations m M F hEq
  have hB := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_pointwise_bounds (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x0 (8*R))
    hω hK0 hgap hF hsmall hcfK (show H=K*ω^(2-p.val)*R^p.val from rfl) hbounds
  have htraces (r : ℝ) (hr : 0 < r) (hrR : r < 8*R) :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_initial_traces (hbball r) hH
      ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) (fun _ hx => hx.trans hrR) subset_rfl)) m M F (hgood r hr hrR)
  have hfminus : ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)),|f z+F| ≤ 2*F := by
    filter_upwards [hf] with z hz
    calc
      _ ≤ |f z|+|F| := abs_add_le _ _
      _ ≤ F+F := add_le_add hz (le_of_eq (abs_of_nonneg hF))
      _ = 2*F := by ring
  have hfplus : ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)),|F-f z| ≤ 2*F := by
    filter_upwards [hf] with z hz
    calc
      _ ≤ |F|+|f z| := abs_sub _ _
      _ ≤ F+F := add_le_add (le_of_eq (abs_of_nonneg hF)) hz
      _ = 2*F := by ring
  obtain ⟨Wminus,hWminus,hDminus,hTminus⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.exists_recentered_forced_harnack_input
    hn p hp x0 hR hH hfullminus hraw.1 (2*ω) (2*F)
    (hfm.add aestronglyMeasurable_const) hfminus hforced.1 hB.1
    (fun x => PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s (x,s)) (fun r hr hrR => (htraces r hr hrR).1)
  obtain ⟨Wplus,hWplus,hDplus,hTplus⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.exists_recentered_forced_harnack_input
    hn p hp x0 hR hH hfullplus hraw.2 (2*ω) (2*F)
    (aestronglyMeasurable_const.sub hfm) hfplus hforced.2 hB.2
    (fun x => PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s (x,s)) (fun r hr hrR => (htraces r hr hrR).2)
  have hminus := hinitial 0 R s H hR hH Wminus (fun z => G (x0+z.1,z.2)) hDminus
    (fun x => PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s (x0+x,s)) hTminus
  have hplus := hinitial 0 R s H hR hH Wplus (fun z => -G (x0+z.1,z.2)) hDplus
    (fun x => PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s (x0+x,s)) hTplus
  dsimp only at hminus hplus
  rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_average_translate x0 R (fun x => PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s (x,s))] at hminus
  rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_average_translate x0 R (fun x => PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s (x,s))] at hplus
  simp only [add_sub_cancel_left] at hminus hplus
  have hsplit := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_average_split hn x0 hR hω hgap (fun x => u (x,s))
    (hgood R hR (by linarith only [hR])).1
  let Aminus := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ *
    ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R,PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s (x,s)
  let Aplus := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ *
    ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R,PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s (x,s)
  have hsum : Aminus+Aplus=ω := by
    simpa only [Aminus,Aplus,PParabolic.Regularity.LocalEnergy.Hot.spatialBall,PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift,PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement,
      sub_self,mul_zero,add_zero] using hsplit.1
  have hsplitA : ω/2 ≤ Aminus ∨ ω/2 ≤ Aplus := by
    simpa only [Aminus,Aplus,PParabolic.Regularity.LocalEnergy.Hot.spatialBall,PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift,PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement,
      sub_self,mul_zero,add_zero] using hsplit.2
  have hmin0 : 0 ≤ Aminus := hminus.1
  have hplus0 : 0 ≤ Aplus := hplus.1
  have hKformula : C1*(1/2:ℝ)^(2-p.val)+2 ≤ K := by rwa [← hc2eq]
  have hcorr := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_harnack_correction_le hp hC1 hK0 hR hω hcorrection
  rcases hsplitA with hAlo | hAlo
  · have hAhi : Aminus ≤ 2*ω := by linarith only [hsum,hplus0,hω]
    rcases hminus.2 with hzero | hcase
    · exact False.elim ((by linarith only [hAlo,hω] : Aminus ≠ 0) hzero)
    rcases hcase with ⟨_hApos,_htrace,_hzero,_hpositive,_hmass,_hτpos,_hτH,_hlarge,_hsmall,hestimate⟩
    have hcomp := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_clock_comparable hp hC1 hK0 hR hω ⟨hAlo,hAhi⟩ hKformula
    have hplateau := PParabolic.Regularity.Internal.LocalEnergy.Weak.ae_plateau_of_harnack_estimate _ Wminus hC2 hAlo hcorr hestimate
    rw [← hc0eq] at hplateau
    refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s,Wminus,G,Or.inl ⟨rfl,rfl⟩,
      hraw.1,hfullminus,hB.1,hWminus,hDminus,hAlo,hAhi,?_,?_,hplateau⟩
    · simpa only [← hc1eq,H,Aminus] using hcomp.2.2.2.1
    · simpa only [← hc2eq,H,Aminus] using hcomp.2.2.2.2
  · have hAhi : Aplus ≤ 2*ω := by linarith only [hsum,hmin0,hω]
    rcases hplus.2 with hzero | hcase
    · exact False.elim ((by linarith only [hAlo,hω] : Aplus ≠ 0) hzero)
    rcases hcase with ⟨_hApos,_htrace,_hzero,_hpositive,_hmass,_hτpos,_hτH,_hlarge,_hsmall,hestimate⟩
    have hcomp := PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_clock_comparable hp hC1 hK0 hR hω ⟨hAlo,hAhi⟩ hKformula
    have hplateau := PParabolic.Regularity.Internal.LocalEnergy.Weak.ae_plateau_of_harnack_estimate _ Wplus hC2 hAlo hcorr hestimate
    rw [← hc0eq] at hplateau
    refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s,Wplus,(fun z => -G z),Or.inr ⟨rfl,rfl⟩,
      hraw.2,hfullplus,hB.2,hWplus,hDplus,hAlo,hAhi,?_,?_,hplateau⟩
    · simpa only [← hc1eq,H,Aplus] using hcomp.2.2.2.1
    · simpa only [← hc2eq,H,Aplus] using hcomp.2.2.2.2

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_good_bottom_oscillation_construction {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C1 C2 K cf θ ε c0 c1 c2 κ : ℝ,
      0 < C1 ∧ 0 < C2 ∧ 1 < K ∧ 0 < cf ∧ θ ∈ Ioo 0 1 ∧
      ε ∈ Ioo 0 1 ∧ 0 < c0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < κ ∧
      c0=(4*C2)⁻¹ ∧ ε<c0 ∧ θ=1-ε/2 ∧
      (C1/K)^(1/(p.val-2)) ≤ 1/4 ∧ K ≥ c2+2 ∧
      cf*K ≤ 1 ∧ cf*K ≤ ε/2 ∧ κ*ε^(2-p.val)*(4:ℝ)^p.val ≥ K+c2 ∧
    ∀ (x0 : PParabolic.Space n) (R ω s m M F : ℝ),
      0 < R → 0 < ω → M-m=ω → 0 ≤ F →
      let H := K*ω^(2-p.val)*R^p.val
      let B := {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 8*R}
      let Q := B ×ˢ Ioo s (s+H)
      ∀ (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B s (s+H) u G →
        AEStronglyMeasurable f (volume.restrict Q) →
        (∀ᵐ z ∂volume.restrict Q, |f z| ≤ F) →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict Q) ∧
          Integrable (fun z => f z*φ.val z) (volume.restrict Q) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict Q) =
            ∫ z, f z*φ.val z ∂volume.restrict Q) →
        (∀ᵐ z ∂volume.restrict Q, m ≤ u z ∧ u z ≤ M) →
        F*R^p.val ≤ cf*ω^(p.val-1) →
        (∀ ρ : ℝ, 0 < ρ → ρ < 8*R →
          MemLp (fun x => u (x,s)) 2
            (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < ρ}) ∧
          Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
            ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => u (x,t)-u (x,s)) 2
              (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < ρ}))
              (𝓝[>] 0) (𝓝 0)) →
        ∃ (v : PParabolic.Space n × ℝ → ℝ) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          ((v=(fun z => u z-m+F*(z.2-s)) ∧ J=G) ∨
            (v=(fun z => M-u z+F*(z.2-s)) ∧ J=(fun z => -G z))) ∧
          PParabolic.IsWeakSupersolutionWith p Q v J ∧
          (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ v z ≤ 2*ω) ∧
          let A0 := (volume {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < R}).toReal⁻¹ *
            ∫ x in {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < R}, v (x,s)
          let τ := min H (C1*R^p.val*A0^(2-p.val))
          ω/2 ≤ A0 ∧ A0 ≤ 2*ω ∧
          c1*ω^(2-p.val)*R^p.val ≤ τ ∧ τ ≤ c2*ω^(2-p.val)*R^p.val ∧
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 4*R} ×ˢ Ioo (s+τ/2) (s+τ)),
              c0*ω ≤ v z) ∧
          ∃ t ∈ Ioo (s+3*τ/4) (s+τ),
            (∀ ρ : ℝ, 0 < ρ → ρ < 8*R →
              MemLp (fun x => v (x,t)) p.q
                (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < ρ}) ∧
              Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
                ∫⁻ a in Ioo (t-h) (t+h), ∫⁻ x in {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < ρ},
                  ENNReal.ofReal (|v (x,a)-v (x,t)|^p.val)) (𝓝[>] 0) (𝓝 0)) ∧
            (∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 4*R},
              c0*ω ≤ v (x,t)) ∧
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*R} ×ˢ Ioo t (s+H)), ε*ω ≤ v z) ∧
            ((∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*R} ×ˢ
                Ioo (s+H-ω^(2-p.val)*R^p.val) (s+H)), m+ε*ω/2 ≤ u z ∧ u z ≤ M) ∨
             (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*R} ×ˢ
                Ioo (s+H-ω^(2-p.val)*R^p.val) (s+H)), m ≤ u z ∧ u z ≤ M-ε*ω/2)) := by
  obtain ⟨κ,hκ,hpersist⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_persistence_clock hn p hp
  obtain ⟨C1,C2,K,cf,θ,ε,c0,c1,c2,hC1,hC2,hK,hcf,hθ,hε,hc0,hc1,hc2,
    hc0eq,hεc0,hθeq,hcorrection,hKc2,hcfK,hcfKε,hκclock,hstage⟩ :=
    Wiener.LocalEnergy.Weak.exists_degenerate_harnack_stage hn p hp κ hκ
  refine ⟨C1,C2,K,cf,θ,ε,c0,c1,c2,κ,hC1,hC2,hK,hcf,hθ,hε,hc0,hc1,hc2,hκ,
    hc0eq,hεc0,hθeq,hcorrection,hKc2,hcfK,hcfKε,hκclock,?_⟩
  intro x0 R ω s m M F hR hω hgap hF
  dsimp only
  intro u f G hE hfm hf hEq hbounds hsmall hgood
  let H := K*ω^(2-p.val)*R^p.val
  let base := ω^(2-p.val)*R^p.val
  have hbase : 0 < base := by dsimp only [base]; positivity
  have hHbase : H=K*base := by dsimp only [H,base]; ring
  have hK0 : 0 < K := zero_lt_one.trans hK
  have hH : 0 < H := by rw [hHbase]; exact mul_pos hK0 hbase
  obtain ⟨v,W,J,hform,hraw,hfull,hboundv,hWV,hdata,hAlo,hAhi,hτlo,hτhi,hplateauW⟩ :=
    hstage x0 R ω s m M F hR hω hgap hF u f G hE hfm hf hEq hbounds hsmall hgood
  let A0 := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ * ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R,v (x,s)
  let τ := min H (C1*R^p.val*A0^(2-p.val))
  have hτpos : 0 < τ := by
    have hlow : 0 < c1*ω^(2-p.val)*R^p.val := by positivity
    exact hlow.trans_le hτlo
  have hτH : τ ≤ H := min_le_left _ _
  have hplateauSub : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*R) ×ˢ Ioo (s+τ/2) (s+τ) ⊆
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R) ×ˢ Ioo s (s+H) := by
    rintro ⟨x,a⟩ ⟨hx,ha⟩
    exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono 0 (by linarith only [hR]) hx,
      by linarith only [ha.1,hτpos],by linarith only [ha.2,hτH]⟩
  have hplateauV0 : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*R) ×ˢ Ioo (s+τ/2) (s+τ)),c0*ω ≤ v (x0+z.1,z.2) := by
    filter_upwards [hplateauW,ae_mono (Measure.restrict_mono hplateauSub le_rfl) hWV] with z hz he
    rwa [he] at hz
  have hplateauV : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (s+τ/2) (s+τ)),c0*ω ≤ v z := by
    apply (PParabolic.Regularity.Internal.LocalEnergy.Weak.ae_spatial_translate_iff x0
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R) ×ˢ Ioo (s+τ/2) (s+τ)) (fun z => c0*ω ≤ v z)).mp
    rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_translate_preimage_cylinder]
    exact hplateauV0
  let I := Ioo (s+3*τ/4) (s+τ)
  have hItime : I ⊆ Ioo s (s+H) := by
    intro a ha
    change s+3*τ/4 < a ∧ a < s+τ at ha
    constructor <;> linarith only [ha.1,ha.2,hτpos,hτH]
  have hIplateau : I ⊆ Ioo (s+τ/2) (s+τ) := by
    intro a ha
    change s+3*τ/4 < a ∧ a < s+τ at ha
    exact ⟨by linarith only [ha.1,hτpos],ha.2⟩
  have hgoodAE := ae_restrict_of_ae_restrict_of_subset hItime
    (PParabolic.Regularity.Internal.LocalEnergy.Weak.ae_degenerate_local_good_slice x0 hfull)
  have hplateauVprod : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R)) (s+τ/2) (s+τ),
      c0*ω ≤ v z := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hplateauV
  have hplateauWprod : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*R)) (s+τ/2) (s+τ),
      c0*ω ≤ W z := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hplateauW
  have hsliceV := ae_restrict_of_ae_restrict_of_subset hIplateau (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hplateauVprod)
  have hsliceW := ae_restrict_of_ae_restrict_of_subset hIplateau (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hplateauWprod)
  have hIne : volume I ≠ 0 := by
    rw [show I=Ioo (s+3*τ/4) (s+τ) from rfl,Real.volume_Ioo]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith only [hτpos])
  obtain ⟨t,ht,hgoodt,hVt,hWt⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hIne
    (hgoodAE.and (hsliceV.and hsliceW))
  have hst : s < t := (hItime ht).1
  have htt : t < s+H := (hItime ht).2
  rcases hdata with ⟨hrawW,hnonW,htopW,hpathsW,hslicesW⟩
  obtain ⟨L,_hL,hWL⟩ := PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.exists_ae_bound_of_memLp_top htopW
  have hboundW : ∃ L : ℝ,∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8*R) ×ˢ Ioo s (s+H)),0 ≤ W z ∧ W z ≤ L := by
    refine ⟨L,?_⟩
    filter_upwards [hnonW,hWL] with z hz hLz
    exact ⟨hz,(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hLz)⟩
  have hWε : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (4*R)),ε*ω ≤ W (x,t) :=
    hWt.mono (fun _ hx => (mul_le_mul_of_nonneg_right hεc0.le hω.le).trans hx)
  have hKclock : K ≤ κ*ε^(2-p.val)*(4:ℝ)^p.val := by linarith only [hκclock,hc2]
  have hpersistentW := hpersist R ω ε K s t (s+H) hR hω hε.1 hst htt
    (by rfl) hKclock W (fun z => J (x0+z.1,z.2))
    hrawW hpathsW hslicesW hboundW hWε
  have hpersistSub : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (2*R) ×ˢ Ioo t (s+H) ⊆
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R) ×ˢ Ioo s (s+H) := by
    exact Set.prod_mono (PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono 0 (by linarith only [hR]))
      (fun _ ha => ⟨hst.trans ha.1,ha.2⟩)
  have hpersistentV0 : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (2*R) ×ˢ Ioo t (s+H)),ε*ω ≤ v (x0+z.1,z.2) := by
    filter_upwards [hpersistentW,ae_mono (Measure.restrict_mono hpersistSub le_rfl) hWV] with z hz he
    rwa [he] at hz
  have hpersistentV : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (2*R) ×ˢ Ioo t (s+H)),ε*ω ≤ v z := by
    apply (PParabolic.Regularity.Internal.LocalEnergy.Weak.ae_spatial_translate_iff x0
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (2*R) ×ˢ Ioo t (s+H)) (fun z => ε*ω ≤ v z)).mp
    rw [PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_translate_preimage_cylinder]
    exact hpersistentV0
  have htfinal : t ≤ s+H-base := by
    have hKscaled := mul_le_mul_of_nonneg_right hKc2 hbase.le
    have hτbound : τ ≤ c2*base := by simpa only [τ,H,A0,base,mul_assoc] using hτhi
    have htsmall : t < s+τ := ht.2
    rw [hHbase]
    nlinarith only [hKscaled,hτbound,htsmall,hbase]
  have hsfinal : s ≤ s+H-base := hst.le.trans htfinal
  have hpower : ω^(p.val-1)*ω^(2-p.val)=ω := by
    rw [← Real.rpow_add hω,show p.val-1+(2-p.val)=1 by ring,Real.rpow_one]
  have hFH : F*H ≤ ε*ω/2 := by
    calc
      F*H = K*(F*R^p.val)*ω^(2-p.val) := by dsimp only [H]; ring
      _ ≤ K*(cf*ω^(p.val-1))*ω^(2-p.val) := by gcongr
      _ = (cf*K)*ω := by
        calc
          K*(cf*ω^(p.val-1))*ω^(2-p.val) =
              (cf*K)*(ω^(p.val-1)*ω^(2-p.val)) := by ring
          _ = (cf*K)*ω := by rw [hpower]
      _ ≤ (ε/2)*ω := mul_le_mul_of_nonneg_right hcfKε hω.le
      _ = ε*ω/2 := by ring
  let Final := PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (2*R) ×ˢ Ioo (s+H-base) (s+H)
  have hfinalPersist : Final ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (2*R) ×ˢ Ioo t (s+H) :=
    Set.prod_mono subset_rfl (fun _ ha => ⟨htfinal.trans_lt ha.1,ha.2⟩)
  have hfinalOuter : Final ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H) :=
    Set.prod_mono (PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono x0 (by linarith only [hR]))
      (fun _ ha => ⟨hsfinal.trans_lt ha.1,ha.2⟩)
  have hfinalPlateau := ae_mono (Measure.restrict_mono hfinalPersist le_rfl) hpersistentV
  have hfinalBounds := ae_mono (Measure.restrict_mono hfinalOuter le_rfl) hbounds
  have hfinalMem : ∀ᵐ z ∂volume.restrict Final,z ∈ Final := ae_restrict_mem
    ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x0 (2*R)).measurableSet.prod measurableSet_Ioo)
  have hfinalBranch :
      (∀ᵐ z ∂volume.restrict Final,m+ε*ω/2 ≤ u z ∧ u z ≤ M) ∨
      (∀ᵐ z ∂volume.restrict Final,m ≤ u z ∧ u z ≤ M-ε*ω/2) := by
    rcases hform with ⟨hform,_hJ⟩ | ⟨hform,_hJ⟩
    · apply Or.inl
      filter_upwards [hfinalPlateau,hfinalBounds,hfinalMem] with z hz hb hm
      have hFtime : F*(z.2-s) ≤ F*H :=
        mul_le_mul_of_nonneg_left (by linarith only [hm.2.2]) hF
      rw [hform] at hz
      exact ⟨by dsimp only at hz; linarith only [hz,hFtime,hFH],hb.2⟩
    · apply Or.inr
      filter_upwards [hfinalPlateau,hfinalBounds,hfinalMem] with z hz hb hm
      have hFtime : F*(z.2-s) ≤ F*H :=
        mul_le_mul_of_nonneg_left (by linarith only [hm.2.2]) hF
      rw [hform] at hz
      exact ⟨hb.1,by dsimp only at hz; linarith only [hz,hFtime,hFH]⟩
  exact ⟨v,J,hform,hraw,hboundv,hAlo,hAhi,hτlo,hτhi,hplateauV,
    t,ht,hgoodt,hVt,hpersistentV,hfinalBranch⟩

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_fixed_top_oscillation_exhaustion {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ K cf θ ε : ℝ, 1 < K ∧ 0 < cf ∧ θ ∈ Ioo 0 1 ∧
      ε ∈ Ioo 0 1 ∧ θ=1-ε/2 ∧
    ∀ (x0 : PParabolic.Space n) (R ω s m M F : ℝ),
      0 < R → 0 < ω → M-m=ω → 0 ≤ F →
      let H := K*ω^(2-p.val)*R^p.val
      let B := {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 8*R}
      let Q := B ×ˢ Ioo s (s+H)
      ∀ (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B s (s+H) u G →
        AEStronglyMeasurable f (volume.restrict Q) →
        (∀ᵐ z ∂volume.restrict Q, |f z| ≤ F) →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict Q) ∧
          Integrable (fun z => f z*φ.val z) (volume.restrict Q) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict Q) =
            ∫ z, f z*φ.val z ∂volume.restrict Q) →
        (∀ᵐ z ∂volume.restrict Q, m ≤ u z ∧ u z ≤ M) →
        F*R^p.val ≤ cf*ω^(p.val-1) →
        ∃ t r : ℕ → ℝ,
          StrictAnti t ∧ Monotone r ∧ Tendsto t atTop (𝓝 s) ∧ Tendsto r atTop (𝓝 R) ∧
          (∀ j, t j ∈ Ioo s (s+H) ∧ 0 < r j ∧ r j ≤ R ∧
            (r j)^p.val=R^p.val-(t j-s)/(K*ω^(2-p.val)) ∧
            t j+K*ω^(2-p.val)*(r j)^p.val=s+H ∧
            F*(r j)^p.val ≤ cf*ω^(p.val-1) ∧
            ∀ ρ : ℝ, 0 < ρ → ρ < 8*r j →
              MemLp (fun x => u (x,t j)) 2
                (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < ρ}) ∧
              Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
                ∫⁻ a in Ioo (t j) (t j+h), eLpNorm (fun x => u (x,a)-u (x,t j)) 2
                  (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < ρ}))
                  (𝓝[>] 0) (𝓝 0)) ∧
          (((∀ j, ∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*r j} ×ˢ
                Ioo (s+H-ω^(2-p.val)*(r j)^p.val) (s+H)),
                m+ε*ω/2 ≤ u z ∧ u z ≤ M) ∧
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*R} ×ˢ
                Ioo (s+H-ω^(2-p.val)*R^p.val) (s+H)), m+ε*ω/2 ≤ u z ∧ u z ≤ M)) ∨
           ((∀ j, ∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*r j} ×ˢ
                Ioo (s+H-ω^(2-p.val)*(r j)^p.val) (s+H)),
                m ≤ u z ∧ u z ≤ M-ε*ω/2) ∧
            (∀ᵐ z ∂volume.restrict
              ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*R} ×ˢ
                Ioo (s+H-ω^(2-p.val)*R^p.val) (s+H)), m ≤ u z ∧ u z ≤ M-ε*ω/2))) := by
  obtain ⟨_C1,_C2,K,cf,θ,ε,_c0,_c1,_c2,_κ,_hC1,_hC2,hK,hcf,hθ,hε,
    _hc0,_hc1,_hc2,_hκ,_hc0eq,_hεc0,hθeq,_hcorr,_hKc2,_hcfK,_hcfKε,_hκclock,hconstruct⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_good_bottom_oscillation_construction hn p hp
  refine ⟨K,cf,θ,ε,hK,hcf,hθ,hε,hθeq,?_⟩
  intro x0 R ω s m M F hR hω hgap hF
  dsimp only
  intro u f G hE hfm hf hEq hbounds hsmall
  let H := K*ω^(2-p.val)*R^p.val
  have hK0 : 0 < K := zero_lt_one.trans hK
  have hH : 0 < H := by dsimp only [H]; positivity
  have hbt : s < s+H := lt_add_of_pos_right s hH
  have hball (r : ℝ) : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r = PParabolic.FunctionSpaces.Internal.poincareBall x0 r := by
    ext x
    simp only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,PParabolic.FunctionSpaces.Internal.poincareBall,PParabolic.Analysis.spatialLength_eq_norm,mem_ofPred_eq]
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 (8*R)) s (s+H) =
      volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)) := by
    rw [hball,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 (8*R))) :=
    isFiniteMeasure_restrict.mpr (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 (8*R)).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo s (s+H))) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 (8*R)) s (s+H)) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 (8*R))).prod (volume.restrict (Ioo s (s+H)))))
  have hfLp : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 (8*R)) s (s+H)) := by
    apply MemLp.of_bound (by rwa [hμ]) F
    rw [hμ]
    exact hf.mono (fun _ hz => by simpa only [Real.norm_eq_abs] using hz)
  have hsource : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.Internal.poincareBall x0 (8*R)) s (s+H)),
      (∫ y,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 (8*R)) s (s+H)) =
        ∫ y,f y*Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 (8*R)) s (s+H) := by
    intro Φ
    rw [hμ]
    let Ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+H)) :=
      ⟨Φ.val,Φ.property.1,Φ.property.2.1,by
        simpa only [hball,PParabolic.spaceTimeCylinder] using Φ.property.2.2⟩
    exact (hEq Ψ).2.2
  have hEball : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.FunctionSpaces.Internal.poincareBall x0 (8*R)) s (s+H) u G := by
    have he : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+H) u G := hE
    rwa [hball] at he
  have hU : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 (8*R)) s (s+H),|u y| ≤ |m|+|M| := by
    rw [hμ]
    filter_upwards [hbounds] with y hy
    apply abs_le.mpr
    constructor
    · have hm := neg_abs_le m
      have hM := abs_nonneg M
      linarith only [hy.1,hm,hM]
    · have hM := le_abs_self M
      have hm := abs_nonneg m
      linarith only [hy.2,hM,hm]
  have hgoodAE := PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.ae_forced_ball_good_bottom hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
    x0 (by positivity : 0 < 8*R) hbt hEball hfLp hsource
    (add_nonneg (abs_nonneg m) (abs_nonneg M)) hU
  let P : ℝ → Prop := fun a => ∀ ρ : ℝ,0 < ρ → ρ < 8*R →
    MemLp (fun x => u (x,a)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 ρ)) ∧
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ q in Ioo a (a+h),
      eLpNorm (fun x => u (x,q)-u (x,a)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 ρ)))
      (𝓝[>] 0) (𝓝 0)
  have hgoodAE' : ∀ᵐ a ∂volume.restrict (Ioo s (s+H)),P a := by
    filter_upwards [hgoodAE] with a ha
    intro ρ hρ hρR
    simpa only [hball] using ha ρ hρ hρR
  obtain ⟨t,hanti,htlim,htgood⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.exists_strictAnti_good_bottom_times hbt P hgoodAE'
  obtain ⟨r,hrmono,hrlim,hrdata⟩ := PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_fixed_top_radii hK0 hω hR t hanti htlim
    (fun j => (htgood j).1)
  have hforce (j : ℕ) : F*(r j)^p.val ≤ cf*ω^(p.val-1) := by
    calc
      _ ≤ F*R^p.val := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hrdata j).1.le (hrdata j).2.1 p.pos.le) hF
      _ ≤ _ := hsmall
  have hlocalgood (j : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ < 8*r j) :=
    (htgood j).2 ρ hρ (hρr.trans_le (mul_le_mul_of_nonneg_left (hrdata j).2.1 (by norm_num)))
  have hbranches (j : ℕ) :
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (2*r j) ×ˢ
        Ioo (s+H-ω^(2-p.val)*(r j)^p.val) (s+H)),m+ε*ω/2 ≤ u z ∧ u z ≤ M) ∨
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (2*r j) ×ˢ
        Ioo (s+H-ω^(2-p.val)*(r j)^p.val) (s+H)),m ≤ u z ∧ u z ≤ M-ε*ω/2) := by
    have hspace : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*r j) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) :=
      PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono x0 (mul_le_mul_of_nonneg_left (hrdata j).2.1 (by norm_num))
    have htime : Ioo (t j) (s+H) ⊆ Ioo s (s+H) := fun _ ha => ⟨(htgood j).1.1.trans ha.1,ha.2⟩
    have hdom := Set.prod_mono hspace htime
    have hclock : t j+K*ω^(2-p.val)*(r j)^p.val=s+H := (hrdata j).2.2.2
    have hlocal := hconstruct x0 (r j) ω (t j) m M F (hrdata j).1 hω hgap hF
    dsimp only at hlocal
    rw [hclock] at hlocal
    obtain ⟨_v,_J,_hform,_hraw,_hbound,_hAlo,_hAhi,_hτlo,_hτhi,_hplateau,
      _q,_hq,_hgoodq,_hplateauq,_hpersist,hbranch⟩ :=
      hlocal u f G ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) hspace htime))
        (hfm.mono_measure (Measure.restrict_mono hdom le_rfl))
        (ae_mono (Measure.restrict_mono hdom le_rfl) hf)
        (PParabolic.Regularity.Internal.LocalEnergy.Weak.forced_equation_restrict_tests hdom hEq)
        (ae_mono (Measure.restrict_mono hdom le_rfl) hbounds)
        (hforce j) (hlocalgood j)
    exact hbranch
  have hproperties (j : ℕ) : t j ∈ Ioo s (s+H) ∧ 0 < r j ∧ r j ≤ R ∧
      (r j)^p.val=R^p.val-(t j-s)/(K*ω^(2-p.val)) ∧
      t j+K*ω^(2-p.val)*(r j)^p.val=s+H ∧
      F*(r j)^p.val ≤ cf*ω^(p.val-1) ∧
      ∀ ρ : ℝ,0 < ρ → ρ < 8*r j →
        MemLp (fun x => u (x,t j)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 ρ)) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ a in Ioo (t j) (t j+h),
          eLpNorm (fun x => u (x,a)-u (x,t j)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 ρ)))
          (𝓝[>] 0) (𝓝 0) :=
    ⟨(htgood j).1,(hrdata j).1,(hrdata j).2.1,(hrdata j).2.2.1,(hrdata j).2.2.2,
      hforce j,hlocalgood j⟩
  have hrpow : Tendsto (fun j => (r j)^p.val) atTop (𝓝 (R^p.val)) :=
    ((Real.continuous_rpow_const p.pos.le).tendsto R).comp hrlim
  rcases PParabolic.Regularity.Internal.LocalEnergy.exists_same_side_subsequence _ _ hbranches with
    ⟨φ,hφ,hside⟩ | ⟨φ,hφ,hside⟩
  · refine ⟨t ∘ φ,r ∘ φ,(fun i j hij => hanti (hφ hij)),hrmono.comp hφ.monotone,
      htlim.comp hφ.tendsto_atTop,hrlim.comp hφ.tendsto_atTop,
      (fun j => hproperties (φ j)),Or.inl ⟨hside,?_⟩⟩
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_fixed_top_receiver_ae_of_exhaustion hn x0 (q := p.val)
      (lam := ω^(2-p.val)) (top := s+H) (r ∘ φ)
      (hrlim.comp hφ.tendsto_atTop) (hrpow.comp hφ.tendsto_atTop)
      (fun z => m+ε*ω/2 ≤ u z ∧ u z ≤ M) hside
  · refine ⟨t ∘ φ,r ∘ φ,(fun i j hij => hanti (hφ hij)),hrmono.comp hφ.monotone,
      htlim.comp hφ.tendsto_atTop,hrlim.comp hφ.tendsto_atTop,
      (fun j => hproperties (φ j)),Or.inr ⟨hside,?_⟩⟩
    exact PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_fixed_top_receiver_ae_of_exhaustion hn x0 (q := p.val)
      (lam := ω^(2-p.val)) (top := s+H) (r ∘ φ)
      (hrlim.comp hφ.tendsto_atTop) (hrpow.comp hφ.tendsto_atTop)
      (fun z => m ≤ u z ∧ u z ≤ M-ε*ω/2) hside

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_forced_oscillation_constants {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ K cf θ : ℝ, 1 < K ∧ 0 < cf ∧ θ ∈ Ioo 0 1 ∧
    ∀ (x0 : PParabolic.Space n) (R ω s m M F : ℝ),
      0 < R → 0 < ω → M-m=ω → 0 ≤ F →
      let H := K*ω^(2-p.val)*R^p.val
      let B := {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 8*R}
      let Q := B ×ˢ Ioo s (s+H)
      ∀ (u f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B s (s+H) u G →
        AEStronglyMeasurable f (volume.restrict Q) →
        (∀ᵐ z ∂volume.restrict Q, |f z| ≤ F) →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict Q) ∧
          Integrable (fun z => f z*φ.val z) (volume.restrict Q) ∧
          (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict Q) =
            ∫ z, f z*φ.val z ∂volume.restrict Q) →
        (∀ᵐ z ∂volume.restrict Q, m ≤ u z ∧ u z ≤ M) →
        F*R^p.val ≤ cf*ω^(p.val-1) →
        ∃ m' M' : ℝ, m ≤ m' ∧ M' ≤ M ∧ M'-m'=θ*ω ∧
          ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 2*R} ×ˢ
              Ioo (s+H-ω^(2-p.val)*R^p.val) (s+H)),
            m' ≤ u z ∧ u z ≤ M' := by
  obtain ⟨K,cf,θ,ε,hK,hcf,hθ,hε,hθeq,hexhaust⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_degenerate_fixed_top_oscillation_exhaustion hn p hp
  refine ⟨K,cf,θ,hK,hcf,hθ,?_⟩
  intro x0 R ω s m M F hR hω hgap hF
  dsimp only
  intro u f G hE hfm hf hEq hbounds hsmall
  obtain ⟨_t,_r,_hanti,_hmono,_htlim,_hrlim,_hproperties,hside⟩ :=
    hexhaust x0 R ω s m M F hR hω hgap hF u f G hE hfm hf hEq hbounds hsmall
  have hεω : 0 ≤ ε*ω := mul_nonneg hε.1.le hω.le
  rcases hside with ⟨_hall,hfinal⟩ | ⟨_hall,hfinal⟩
  · refine ⟨m+ε*ω/2,M,by linarith only [hεω],le_rfl,?_,hfinal⟩
    rw [hθeq,← hgap]
    ring
  · refine ⟨m,M-ε*ω/2,le_rfl,by linarith only [hεω],?_,hfinal⟩
    rw [hθeq,← hgap]
    ring

end Wiener.LocalEnergy.Weak
