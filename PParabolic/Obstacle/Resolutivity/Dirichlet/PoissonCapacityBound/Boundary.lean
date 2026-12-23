/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Continuity of the boundary values for the comparison problem. -/
module
import PParabolic.Analysis.Exponent
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.LipschitzBoundary
import PParabolic.FunctionSpaces.Sobolev.SobolevWitness
import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Elliptic.EllipticBoundaryDecay.Foundation
import Mathlib.Analysis.Calculus.ContDiff.Defs
import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.PoissonConstruction
import PParabolic.Dirichlet.LipschitzCylinder.DirichletBarriers.ExteriorDensity
import PParabolic.Dirichlet.Resolutivity.Dirichlet.CylinderBoundaryDecay.Decay
import PParabolic.Obstacle.Resolutivity.Dirichlet.PoissonCapacityBound.Minimizer
import PParabolic.Elliptic.BoxUnion.UsePoissonPositiveParts
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section

open Set MeasureTheory Filter Wiener Wiener.Comparison
open scoped Topology ENNReal ContDiff

namespace Wiener.Resolutivity.Dirichlet

private theorem dc25_centered_ball_volume_translate {n : ℕ}
    (c : PParabolic.Space n) (r : ℝ) :
    volume (PParabolic.Elliptic.Internal.Comparison.centeredBall c r) = volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) r) := by
  have hmap : Measure.map (fun x : PParabolic.Space n => x-c) volume = volume := by
    simpa only [sub_eq_add_neg] using (map_add_right_eq_self volume (-c))
  have hpre : (id - fun _ : PParabolic.Space n => c) ⁻¹'
      PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) r = PParabolic.Elliptic.Internal.Comparison.centeredBall c r := by
    ext x
    simp [PParabolic.Elliptic.Internal.Comparison.centeredBall]
  have h := congrArg
    (fun μ : Measure (PParabolic.Space n) => μ (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) r)) hmap
  change (Measure.map (id - fun _ : PParabolic.Space n => c) volume)
      (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) r) = _ at h
  rw [Measure.map_apply
    (measurable_id.sub (measurable_const : Measurable fun _ : PParabolic.Space n => c))
    (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen (0 : PParabolic.Space n) r).measurableSet] at h
  rw [hpre] at h
  exact h

private theorem dc25_boundary_decay_packet {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b)
    (M : ℝ) (hM : 0 ≤ M)
    (hbnd : ∀ᵐ x ∂volume.restrict D, |b.toFun x| ≤ M)
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ frontier D) (ε : ℝ) (hε : 0 < ε) :
    ∃ ν r0 : ℝ, 0 < ν ∧ 0 < r0 ∧
      (∀ s : ℝ, 0 < s → s ≤ r0 →
        ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s) ≤
          volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D)) ∧
      PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 1
        (fun x => max (b.toFun x-g x0-ε) 0)
        (fun x => if g x0+ε < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0) ∧
      PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 1
        (fun x => max (g x0-ε-b.toFun x) 0)
        (fun x => if b.toFun x < g x0-ε then -PParabolic.HilbertVec.ofVec (b.grad x) else 0) ∧
      Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 (fun x => max (b.toFun x-g x0-ε) 0))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 (fun x => max (g x0-ε-b.toFun x) 0))
        (𝓝[>] 0) (𝓝 0) := by
  let wp : PParabolic.Space n → ℝ := fun x => max (b.toFun x-g x0-ε) 0
  let wm : PParabolic.Space n → ℝ := fun x => max (g x0-ε-b.toFun x) 0
  let Gp : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    if g x0+ε < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0
  let Gm : PParabolic.Space n → PParabolic.HilbertVec n := fun x =>
    if b.toFun x < g x0-ε then -PParabolic.HilbertVec.ofVec (b.grad x) else 0
  have hpositiveParts := PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.poisson_boundary_positive_parts_for_fixed_minimizer
      hn p D hD hDb hDl g hg b htrace heq M hM hbnd
  rcases hpositiveParts with ⟨_,⟨_,hpositiveParts⟩⟩
  obtain ⟨rCap,hrCap,_hosc,hparts⟩ := hpositiveParts x0 hx0 ε hε
  dsimp only [wp,wm,Gp,Gm] at hparts
  rcases hparts with
    ⟨htraceP,htraceM,hsubP,hsubM,hposP,hposM,hboundP,hboundM⟩
  obtain ⟨ν,rExt,hν,hrExt,hdens⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.lipschitz_boundary_exterior_density hn D hD hDl x0 hx0
  let r0 : ℝ := min rCap rExt
  have hr0 : 0 < r0 := by dsimp [r0]; exact lt_min hrCap hrExt
  have hballCap : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0 ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rCap := by
    intro x hx
    change PParabolic.spatialLength (x-x0) < rCap
    change PParabolic.spatialLength (x-x0) < r0 at hx
    exact hx.trans_le (min_le_left _ _)
  have hdensSmall : ∀ s : ℝ, 0 < s → s ≤ r0 →
      ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s) ≤
        volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D) := by
    intro s hs hsr
    rw [dc25_centered_ball_volume_translate x0 s]
    exact hdens s hs (hsr.trans (min_le_right rCap rExt))
  have htracePSmall : PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 wp := by
    intro χ hχ hcχ hsχ
    exact htraceP χ hχ hcχ (hsχ.trans hballCap)
  have htraceMSmall : PParabolic.Elliptic.Internal.Comparison.HasLocalZeroTrace p D x0 r0 wm := by
    intro χ hχ hcχ hsχ
    exact htraceM χ hχ hcχ (hsχ.trans hballCap)
  have hsubPSmall : PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 wp Gp 1 := by
    rcases hsubP with ⟨hBS,hineq⟩
    refine ⟨?_,?_⟩
    · intro r hr hrr
      exact hBS r hr (lt_of_lt_of_le hrr (min_le_left rCap rExt))
    · intro φ hφ hcφ hsφ
      exact hineq φ hφ hcφ (hsφ.trans hballCap)
  have hsubMSmall : PParabolic.Elliptic.Internal.Comparison.LocalEllipticSubsolution p D x0 r0 wm Gm 1 := by
    rcases hsubM with ⟨hBS,hineq⟩
    refine ⟨?_,?_⟩
    · intro r hr hrr
      exact hBS r hr (lt_of_lt_of_le hrr (min_le_left rCap rExt))
    · intro φ hφ hcφ hsφ
      exact hineq φ hφ hcφ (hsφ.trans hballCap)
  have hposPSmall :
      ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), 0 ≤ wp x :=
    Eventually.of_forall hposP
  have hposMSmall :
      ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0), 0 ≤ wm x :=
    Eventually.of_forall hposM
  have hboundPSmall :
      ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0),
        wp x ≤ M + |g x0| :=
    ae_mono (Measure.restrict_mono_set volume inter_subset_left) hboundP
  have hboundMSmall :
      ∀ᵐ x ∂volume.restrict (D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 r0),
        wm x ≤ M + |g x0| :=
    ae_mono (Measure.restrict_mono_set volume inter_subset_left) hboundM
  have hdataP : PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 1 wp Gp :=
    ⟨hD,hDl,hx0,hr0,by norm_num,hdensSmall,hsubPSmall,htracePSmall,
      hposPSmall,⟨M+|g x0|,hboundPSmall⟩⟩
  have hdataM : PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 1 wm Gm :=
    ⟨hD,hDl,hx0,hr0,by norm_num,hdensSmall,hsubMSmall,htraceMSmall,
      hposMSmall,⟨M+|g x0|,hboundMSmall⟩⟩
  obtain ⟨theta,gamma,C,htheta,htheta1,hgamma,hgamma1,hC,hdecay⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.db_dc24_full_range_boundary_decay hn p ν hν
  have hdecayP := hdecay D x0 r0 1 wp Gp hdataP
  have hdecayM := hdecay D x0 r0 1 wm Gm hdataM
  exact ⟨ν,r0,hν,hr0,hdensSmall,hdataP,hdataM,hdecayP.2,hdecayM.2⟩

private theorem dc25_boundary_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b)
    (heq : PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b)
    (M : ℝ) (hM : 0 ≤ M)
    (hbnd : ∀ᵐ x ∂volume.restrict D, |b.toFun x| ≤ M)
    (v : PParabolic.Space n → ℝ) (hv : v =ᵐ[volume.restrict D] b.toFun)
    (hvcont : ContinuousOn v D) (x0 : PParabolic.Space n)
    (hx0 : x0 ∈ frontier D) :
    ∃ F : PParabolic.Space n → ℝ,
      (∀ x ∈ D, F x = v x) ∧ (∀ x ∉ D, F x = g x) ∧
      Tendsto F (𝓝 x0) (𝓝 (g x0)) := by
  classical
  let F : PParabolic.Space n → ℝ := fun x => if x ∈ D then v x else g x
  refine ⟨F,?_,?_,?_⟩
  · intro x hx
    simp [F,hx]
  · intro x hx
    simp [F,hx]
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    let e : ℝ := ε/3
    have he : 0 < e := by dsimp [e]; linarith
    obtain ⟨ν,r0,hν,hr0,hdens,hdataP,hdataM,hlimP,hlimM⟩ :=
      dc25_boundary_decay_packet hn p D hD hDb hDl g hg b htrace heq
        M hM hbnd x0 hx0 e he
    obtain ⟨δP,hδP,hsmallP⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.boundaryMaximum_tendsto_small_radius D x0
        (fun x => max (b.toFun x-g x0-e) 0) e he hlimP
    obtain ⟨δM,hδM,hsmallM⟩ :=
      PParabolic.Dirichlet.Internal.Comparison.boundaryMaximum_tendsto_small_radius D x0
        (fun x => max (g x0-e-b.toFun x) 0) e he hlimM
    obtain ⟨rOsc,hrOsc,hosc⟩ :=
      PParabolic.Elliptic.Internal.Comparison.exists_centeredBall_oscillation_radius g hg.continuous x0 e he
    let ρ : ℝ := min (min δP δM) rOsc / 2
    have hρ : 0 < ρ := by dsimp [ρ]; positivity
    have hminP : min (min δP δM) rOsc ≤ δP :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hminM : min (min δP δM) rOsc ≤ δM :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hminOsc : min (min δP δM) rOsc ≤ rOsc := min_le_right _ _
    have hρP : ρ < δP := by dsimp [ρ]; nlinarith
    have hρM : ρ < δM := by dsimp [ρ]; nlinarith
    have hρOsc : ρ < rOsc := by dsimp [ρ]; nlinarith
    have hsP := hsmallP ρ hρ hρP
    have hsM := hsmallM ρ hρ hρM
    let U : Set (PParabolic.Space n) := D ∩ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ
    have hU : IsOpen U := by
      dsimp [U]
      exact hD.inter (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 ρ)
    let fP : PParabolic.Space n → EReal := fun x =>
      ((D.indicator (fun y => max (b.toFun y-g x0-e) 0) x : ℝ) : EReal)
    let fM : PParabolic.Space n → EReal := fun x =>
      ((D.indicator (fun y => max (g x0-e-b.toFun y) 0) x : ℝ) : EReal)
    have hessPRaw : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ),
        fP x ≤ essSup fP (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)) := ae_le_essSup
    have hessMRaw : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ),
        fM x ≤ essSup fM (volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ)) := ae_le_essSup
    have hessP : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ),
        ((D.indicator (fun y => max (b.toFun y-g x0-e) 0) x : ℝ) : EReal) ≤
          PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 (fun y => max (b.toFun y-g x0-e) 0) ρ := by
      simpa only [fP,PParabolic.Elliptic.Internal.Comparison.boundaryMaximum] using hessPRaw
    have hessM : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ),
        ((D.indicator (fun y => max (g x0-e-b.toFun y) 0) x : ℝ) : EReal) ≤
          PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 (fun y => max (g x0-e-b.toFun y) 0) ρ := by
      simpa only [fM,PParabolic.Elliptic.Internal.Comparison.boundaryMaximum] using hessMRaw
    have hsupPball : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ),
        ((D.indicator (fun y => max (b.toFun y-g x0-e) 0) x : ℝ) : EReal) < (e:EReal) := by
      filter_upwards [hessP] with x hx
      exact hx.trans_lt hsP
    have hsupMball : ∀ᵐ x ∂volume.restrict (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ),
        ((D.indicator (fun y => max (g x0-e-b.toFun y) 0) x : ℝ) : EReal) < (e:EReal) := by
      filter_upwards [hessM] with x hx
      exact hx.trans_lt hsM
    have hsupP : ∀ᵐ x ∂volume.restrict U,
        ((D.indicator (fun y => max (b.toFun y-g x0-e) 0) x : ℝ) : EReal) < (e:EReal) :=
      ae_mono (Measure.restrict_mono_set volume inter_subset_right) hsupPball
    have hsupM : ∀ᵐ x ∂volume.restrict U,
        ((D.indicator (fun y => max (g x0-e-b.toFun y) 0) x : ℝ) : EReal) < (e:EReal) :=
      ae_mono (Measure.restrict_mono_set volume inter_subset_right) hsupMball
    have hvU : v =ᵐ[volume.restrict U] b.toFun :=
      ae_mono (Measure.restrict_mono_set volume inter_subset_left) hv
    have hvcontU : ContinuousOn v U := hvcont.mono inter_subset_left
    have hplusCont : ContinuousOn (fun x => max (v x-g x0-e) 0) U := by
      fun_prop
    have hminusCont : ContinuousOn (fun x => max (g x0-e-v x) 0) U := by
      fun_prop
    have hplusAE : ∀ᵐ x ∂volume.restrict U, max (v x-g x0-e) 0 ≤ e := by
      filter_upwards [hsupP,hvU,ae_restrict_mem hU.measurableSet] with x hxP hxv hxU
      have hxP' : (max (b.toFun x-g x0-e) 0 : ℝ) < e := by
        have hxP'' := hxP
        have hxD : x ∈ D := hxU.1
        simp only [Set.indicator_of_mem hxD] at hxP''
        exact EReal.coe_lt_coe_iff.mp hxP''
      rw [← hxv] at hxP'
      exact le_of_lt hxP'
    have hminusAE : ∀ᵐ x ∂volume.restrict U, max (g x0-e-v x) 0 ≤ e := by
      filter_upwards [hsupM,hvU,ae_restrict_mem hU.measurableSet] with x hxM hxv hxU
      have hxM' : (max (g x0-e-b.toFun x) 0 : ℝ) < e := by
        have hxM'' := hxM
        have hxD : x ∈ D := hxU.1
        simp only [Set.indicator_of_mem hxD] at hxM''
        exact EReal.coe_lt_coe_iff.mp hxM''
      rw [← hxv] at hxM'
      exact le_of_lt hxM'
    have hplusPoint := PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spatial U hU
      (fun x => max (v x-g x0-e) 0) (fun _ => e)
      hplusCont continuousOn_const hplusAE
    have hminusPoint := PParabolic.Dirichlet.Internal.Comparison.continuous_ae_order_on_open_spatial U hU
      (fun x => max (g x0-e-v x) 0) (fun _ => e)
      hminusCont continuousOn_const hminusAE
    have hpoint (y : PParabolic.Space n) (hyD : y ∈ D) (hyB : y ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ) :
        |v y-g x0| ≤ 2*e := by
      have hplus := hplusPoint y ⟨hyD,hyB⟩
      have hminus := hminusPoint y ⟨hyD,hyB⟩
      have hu : v y-g x0-e ≤ e := (le_max_left _ _).trans hplus
      have hl : g x0-e-v y ≤ e := (le_max_left _ _).trans hminus
      apply abs_le.mpr
      constructor <;> linarith
    have hxBall : x0 ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ := by
      change PParabolic.spatialLength (x0-x0) < ρ
      rw [sub_self,PParabolic.Analysis.spatialLength_eq_norm]
      simp [hρ]
    have hballMem : PParabolic.Elliptic.Internal.Comparison.centeredBall x0 ρ ∈ 𝓝 x0 :=
      (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen x0 ρ).mem_nhds hxBall
    filter_upwards [hballMem] with y hy
    have hyOsc : y ∈ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 rOsc := by
      change PParabolic.spatialLength (y-x0) < rOsc
      exact (show PParabolic.spatialLength (y-x0) < ρ from hy).trans hρOsc
    by_cases hyD : y ∈ D
    · have hval := hpoint y hyD hy
      rw [Real.dist_eq]
      simp [F,hyD]
      dsimp [e] at hval ⊢
      nlinarith
    · have hosc' := hosc y hyOsc
      rw [Real.dist_eq]
      simp [F,hyD]
      dsimp [e] at hosc' ⊢
      linarith

/-- In dimension at least two, on a bounded open Lipschitz domain with smooth boundary lift, the
full-range Poisson minimizer has a representative continuous on the closure, with the original
boundary values and the full positive-part decay bound at each boundary point. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.db_dc25_continuous_boundary {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDl : PParabolic.Analysis.HasLipschitzBoundary D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q, ∃ v : PParabolic.Space n → ℝ,
      PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧ PParabolic.Elliptic.Internal.Comparison.PoissonEquation p D hD hDb hDl b ∧
      v =ᵐ[volume.restrict D] b.toFun ∧
      ContinuousOn v (closure D) ∧
      (∀ x ∈ frontier D, v x = g x) ∧
      (∀ x0 : PParabolic.Space n, x0 ∈ frontier D → ∀ ε : ℝ, 0 < ε →
        (g x0-ε : EReal) ≤ Filter.liminf (fun x => (v x:EReal)) (𝓝[D] x0) ∧
        Filter.liminf (fun x => (v x:EReal)) (𝓝[D] x0) ≤
          Filter.limsup (fun x => (v x:EReal)) (𝓝[D] x0) ∧
        Filter.limsup (fun x => (v x:EReal)) (𝓝[D] x0) ≤ (g x0+ε:EReal)) ∧
      (∀ x0 : PParabolic.Space n, x0 ∈ frontier D → ∀ ε : ℝ, 0 < ε →
        ∃ ν r0 : ℝ, 0 < ν ∧ 0 < r0 ∧
          (∀ s : ℝ, 0 < s → s ≤ r0 →
            ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s) ≤
              volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D)) ∧
          PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 1
            (fun x => max (b.toFun x-g x0-ε) 0)
            (fun x => if g x0+ε < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0) ∧
          PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 1
            (fun x => max (g x0-ε-b.toFun x) 0)
            (fun x => if b.toFun x < g x0-ε then -PParabolic.HilbertVec.ofVec (b.grad x) else 0) ∧
          Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 (fun x => max (b.toFun x-g x0-ε) 0))
            (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 (fun x => max (g x0-ε-b.toFun x) 0))
            (𝓝[>] 0) (𝓝 0)) := by
  classical
  obtain ⟨b,htrace,heq,M,hM,hbnd,hrest⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Dirichlet.db_dc25_poisson_minimizer hn p D hD hDb hDl g hg
  rcases hrest with ⟨_f,hfAE,hfcont,_t0,_ht0,_hslice,v0,hv0,hv0cont⟩
  let F : PParabolic.Space n → ℝ := fun x => if x ∈ D then v0 x else g x
  have hFinside : ∀ x ∈ D, F x = v0 x := by
    intro x hx
    simp [F, hx]
  have hFoutside : ∀ x ∉ D, F x = g x := by
    intro x hx
    simp [F, hx]
  have hxNot (x : PParabolic.Space n) (hx : x ∈ frontier D) : x ∉ D := by
    intro hxD
    have hxI : x ∈ interior D := by simpa only [hD.interior_eq] using hxD
    exact hx.2 hxI
  have hFboundary : ∀ x ∈ frontier D, F x = g x := by
    intro x hx
    exact hFoutside x (hxNot x hx)
  have hboundaryLimit : ∀ x0 : PParabolic.Space n, x0 ∈ frontier D →
      Tendsto F (𝓝 x0) (𝓝 (g x0)) := by
    intro x0 hx0
    obtain ⟨F',hF'in,hF'out,hlim⟩ := Wiener.Resolutivity.Dirichlet.dc25_boundary_limit
      hn p D hD hDb hDl g hg b htrace heq M hM hbnd v0 hv0 hv0cont x0 hx0
    have hEq : F' = F := by
      funext y
      by_cases hyD : y ∈ D
      · rw [hF'in y hyD,hFinside y hyD]
      · rw [hF'out y hyD,hFoutside y hyD]
    rw [hEq] at hlim
    exact hlim
  have hcontAt (x : PParabolic.Space n) (hxcl : x ∈ closure D) : ContinuousAt F x := by
    by_cases hxD : x ∈ D
    · have hnear : D ∈ 𝓝 x := hD.mem_nhds hxD
      have hEq : F =ᶠ[𝓝 x] v0 := by
        filter_upwards [hnear] with y hy
        exact hFinside y hy
      have hvAt : ContinuousAt v0 x := hv0cont.continuousAt hnear
      have hFAt : Tendsto F (𝓝 x) (𝓝 (v0 x)) := hvAt.congr' hEq.symm
      change Tendsto F (𝓝 x) (𝓝 (F x))
      rw [hFinside x hxD]
      exact hFAt
    · have hxfront : x ∈ frontier D := by
        refine ⟨hxcl,?_⟩
        intro hxI
        exact hxD (interior_subset hxI)
      change Tendsto F (𝓝 x) (𝓝 (F x))
      rw [hFboundary x hxfront]
      exact hboundaryLimit x hxfront
  have hFcont : ContinuousOn F (closure D) := by
    intro x hx
    exact (hcontAt x hx).continuousWithinAt
  have hFeq : F =ᵐ[volume.restrict D] b.toFun := by
    filter_upwards [ae_restrict_mem hD.measurableSet,hv0] with x hxD hx
    rw [hFinside x hxD,hx]
  have hdisplay : ∀ x0 : PParabolic.Space n, x0 ∈ frontier D → ∀ ε : ℝ, 0 < ε →
      (g x0-ε:EReal) ≤ Filter.liminf (fun x => (F x:EReal)) (𝓝[D] x0) ∧
      Filter.liminf (fun x => (F x:EReal)) (𝓝[D] x0) ≤
        Filter.limsup (fun x => (F x:EReal)) (𝓝[D] x0) ∧
      Filter.limsup (fun x => (F x:EReal)) (𝓝[D] x0) ≤ (g x0+ε:EReal) := by
    intro x0 hx0 ε hε
    have hFlimR : Tendsto F (𝓝[D] x0) (𝓝 (g x0)) :=
      (hboundaryLimit x0 hx0).mono_left nhdsWithin_le_nhds
    have hFlim : Tendsto (fun x : PParabolic.Space n => (F x:EReal)) (𝓝[D] x0)
        (𝓝 (g x0:EReal)) := (EReal.tendsto_coe).2 hFlimR
    have hnebot : NeBot (𝓝[D] x0) := mem_closure_iff_nhdsWithin_neBot.mp hx0.1
    have hliminf : Filter.liminf (fun x => (F x:EReal)) (𝓝[D] x0) = (g x0:EReal) :=
      @Filter.Tendsto.liminf_eq EReal (PParabolic.Space n) inferInstance inferInstance
        inferInstance (𝓝[D] x0) (fun x => (F x:EReal)) (g x0) hnebot hFlim
    have hlimsup : Filter.limsup (fun x => (F x:EReal)) (𝓝[D] x0) = (g x0:EReal) :=
      @Filter.Tendsto.limsup_eq EReal (PParabolic.Space n) inferInstance inferInstance
        inferInstance (𝓝[D] x0) (fun x => (F x:EReal)) (g x0) hnebot hFlim
    rw [hliminf,hlimsup]
    constructor
    · exact EReal.coe_le_coe_iff.mpr (by linarith)
    · constructor
      · rfl
      · exact EReal.coe_le_coe_iff.mpr (by linarith)
  have hpacket : ∀ x0 : PParabolic.Space n, x0 ∈ frontier D → ∀ ε : ℝ, 0 < ε →
      ∃ ν r0 : ℝ, 0 < ν ∧ 0 < r0 ∧
        (∀ s : ℝ, 0 < s → s ≤ r0 →
          ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s) ≤
            volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D)) ∧
        PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 1
          (fun x => max (b.toFun x-g x0-ε) 0)
          (fun x => if g x0+ε < b.toFun x then PParabolic.HilbertVec.ofVec (b.grad x) else 0) ∧
        PParabolic.Elliptic.Internal.Comparison.BoundaryDecayData p ν D x0 r0 1
          (fun x => max (g x0-ε-b.toFun x) 0)
          (fun x => if b.toFun x < g x0-ε then -PParabolic.HilbertVec.ofVec (b.grad x) else 0) ∧
        Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 (fun x => max (b.toFun x-g x0-ε) 0))
          (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (PParabolic.Elliptic.Internal.Comparison.boundaryMaximum D x0 (fun x => max (g x0-ε-b.toFun x) 0))
          (𝓝[>] 0) (𝓝 0) := by
    intro x0 hx0 ε hε
    exact Wiener.Resolutivity.Dirichlet.dc25_boundary_decay_packet hn p D hD hDb hDl g hg b htrace heq
      M hM hbnd x0 hx0 ε hε
  refine ⟨b,F,htrace,heq,hFeq,hFcont,hFboundary,hdisplay,hpacket⟩

end Wiener.Resolutivity.Dirichlet
end
