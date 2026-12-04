/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.LogarithmicChangeOfVariables
public import PParabolic.Regularity.Continuity.ReciprocalSquareEstimate
public import PParabolic.Regularity.Continuity.RawTruncationEnergy
public import PParabolic.Regularity.Continuity.CubeLevelSetInequality
public import PParabolic.Regularity.Continuity.CutoffTransportEstimate
public import PParabolic.Regularity.Continuity.NormalizedReactionRecurrence
public import PParabolic.Regularity.Continuity.NormalizedMomentAndLevelRecurrence
import Mathlib.Tactic
import PParabolic.Regularity.Continuity.NormalizedLowSetIteration.TransformedReactionEnergy
public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Regularity

private theorem dr8Step3_rawOpen_of_full {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (a b : ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v g) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (PParabolic.spaceTimeCylinder D a b) v g := by
  have hprod : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
      volume.restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
      PParabolic.spaceTimeCylinder, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hprod]
    exact hE.value_memLp.aestronglyMeasurable
  · rw [← hprod]
    exact hE.gradient_memLp.aestronglyMeasurable
  · intro E hEopen hEcompact c d hcd hcontain
    by_cases hEnonempty : E.Nonempty
    · obtain ⟨x, hx⟩ := hEnonempty
      have hmid : (c+d)/2 ∈ Icc c d := by constructor <;> linarith
      have hED : E ⊆ D := by
        intro z hz
        have hz' := hcontain (a := (z, (c+d)/2)) ⟨subset_closure hz, hmid⟩
        exact hz'.1
      have htime : Ioo c d ⊆ Ioo a b := by
        intro t ht
        have ht' := hcontain (a := (x, t)) ⟨subset_closure hx, ⟨ht.1.le, ht.2.le⟩⟩
        exact ht'.2
      exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) hED htime)
    · have hEempty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hEnonempty
      subst E
      refine ⟨?_, ?_, ?_⟩
      · have hzero : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            (∅ : Set (PParabolic.Space n)) c d = 0 := by
          simp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
        have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            (∅ : Set (PParabolic.Space n)) c d ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
          rw [hzero]
          exact bot_le
        exact hE.value_memLp.mono_measure hμ
      · have hzero : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            (∅ : Set (PParabolic.Space n)) c d = 0 := by
          simp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
        have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            (∅ : Set (PParabolic.Space n)) c d ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
          rw [hzero]
          exact bot_le
        exact hE.gradient_memLp.mono_measure hμ
      · filter_upwards [] with t
        intro i φ hφsmooth hφcompact hφsupport
        simp

private theorem dr8Step3_choose_J {p : PParabolic.Exponent} (H1 G ν : ℝ)
    (hH1 : 0 < H1) (hG : 0 < G) (hν : 0 < ν) :
    ∃ J : ℕ, 0 < J ∧
      (((2*H1)^(p.val/(p.val-1)) * G^(1/(p.val-1)) / (J:ℝ))^
        ((p.val-1)/p.val)) ≤ ν := by
  let C : ℝ := (2*H1)^(p.val/(p.val-1))*G^(1/(p.val-1))
  have hC : 0 < C := by dsimp [C]; positivity
  have hr : 0 < p.val/(p.val-1) := by have := p.one_lt; positivity
  have hνpow : 0 < ν^(p.val/(p.val-1)) := Real.rpow_pos_of_pos hν _
  obtain ⟨J, hJ⟩ := exists_nat_gt (C / ν^(p.val/(p.val-1)))
  have hJreal : C / ν^(p.val/(p.val-1)) < (J:ℝ) := hJ
  have hJpos : 0 < (J:ℝ) := lt_trans (by positivity) hJreal
  have hmul : C < ν^(p.val/(p.val-1))*(J:ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hνpow).mp hJreal
  have hdiv : C/(J:ℝ) < ν^(p.val/(p.val-1)) :=
    (div_lt_iff₀ hJpos).2 (by nlinarith [hmul])
  have hq : 0 < (p.val-1)/p.val := by have := p.one_lt; positivity
  have hpow := Real.rpow_lt_rpow (le_of_lt (by positivity : 0 < C/(J:ℝ))) hdiv hq
  have hpne : p.val ≠ 0 := ne_of_gt p.pos
  have hp1ne : p.val-1 ≠ 0 := ne_of_gt (by linarith [p.one_lt])
  have hexp : (p.val/(p.val-1))*((p.val-1)/p.val) = 1 := by
    field_simp [hpne, hp1ne]
  have hright : (ν^(p.val/(p.val-1)))^((p.val-1)/p.val) = ν := by
    rw [← Real.rpow_mul (le_of_lt hν), hexp, Real.rpow_one]
  refine ⟨J, by exact_mod_cast hJpos, ?_⟩
  simpa only [C, hright] using hpow.le

private theorem dr8_step3_claim2 {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ δ ell H1 : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ell ∧ ell < 1 ∧ 0 < H1 ∧
    ∀ (G0 : ℝ), 0 < G0 →
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
    ∃ J : ℕ, 0 < J ∧
      (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
        ((p.val-1)/p.val)) ≤ ν ∧
    ∀ (M ρ : ℝ), 0 < M → 0 < ρ → ∀ (s : ℝ) (y : PParabolic.Space n)
      (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      ∀ u : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p U u →
        let T : ℝ := δ*M^(2-p.val)*ρ^p.val
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U →
        (∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z) →
        ∀ (f : PParabolic.Space n → ℝ),
          Integrable f (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)) →
          Tendsto (fun r : ℝ => (ENNReal.ofReal r)⁻¹ *
            ∫⁻ t in Ioo s (s+r), ∫⁻ x, ‖u (x,t)-f x‖ₑ
              ∂(volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)))
            (𝓝[>] 0) (𝓝 0) →
          α*(volume (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y)).toReal ≤
            volume.real (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube ρ y ∩ {x | M ≤ f x}) →
          ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.IsWeakSupersolutionWith p U u G ∧
            let a : ℝ := 2-p.val
            let v : PParabolic.Space n × ℝ → ℝ := fun z =>
              M⁻¹*Real.exp (z.2/a)*u
                (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
            let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
              (ρ*(M⁻¹*Real.exp (z.2/a))) •
                G (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
            ∀ (τ0 : ℝ), 0 < τ0 →
              let k0 : ℝ := ell*Real.exp (τ0/a)
              let hwin : ℝ := k0^a
              let t0 : ℝ := τ0+hwin
              let t1 : ℝ := τ0+2*hwin
              (∀ j : ℕ,
                (∫ z, ‖(if v z < k0/(2:ℝ)^j then -g z else 0)‖^p.val
                  ∂volume.restrict
                    (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)) ≤
                  G0*(k0/(2:ℝ)^j)^p.val *
                    (volume.restrict
                      (PParabolic.spaceTimeCylinder
                        (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real univ) →
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (Metric.ball (0:PParabolic.Space n) 8)
                t0 t1 v g ∧
              (∀ᵐ t ∂volume.restrict (Ioo t0 t1), ∀ j : ℕ,
                α/2*(volume (Metric.ball (0:PParabolic.Space n) 1)).toReal ≤
                  volume.real {x | x ∈ Metric.ball (0:PParabolic.Space n) 8 ∧
                    k0/(2:ℝ)^j ≤ v (x,t)}) ∧
              (∀ j : ℕ, ∀ᵐ t ∂volume.restrict (Ioo t0 t1),
                (k0/(2:ℝ)^j/2) *
                  (PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 8)).real
                    {x | v (x,t) < k0/(2:ℝ)^(j+1)} ≤
                H1 * ∫ x in {x | k0/(2:ℝ)^(j+1) ≤ v (x,t) ∧
                    v (x,t) < k0/(2:ℝ)^j}, ‖g (x,t)‖
                    ∂PParabolic.FunctionSpaces.spatialMeasure (Metric.ball (0:PParabolic.Space n) 8)) ∧
              PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
                (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)
                v g ∧
              (∀ᵐ z ∂volume.restrict
                (PParabolic.spaceTimeCylinder
                  (Metric.ball (0:PParabolic.Space n) 8) t0 t1), 0 ≤ v z) ∧
              (volume.restrict
                  (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real
                (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1 ∩
                  {z | v z < k0/(2:ℝ)^J}) ≤
                ν * (volume.restrict
                  (PParabolic.spaceTimeCylinder (Metric.ball (0:PParabolic.Space n) 8) t0 t1)).real
                  univ ∧
              ∃ σ : ℝ, σ = ell*(2:ℝ)^(-(J:ℝ)-1) ∧ 0 < σ := by
  obtain ⟨δ,ell,H1,hδ,hδ1,hell,hell1,hH1,hstep2⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_step2_claim1 hn p hp1 hp2 α hα hα1
  refine ⟨δ,ell,H1,hδ,hδ1,hell,hell1,hH1,?_⟩
  intro G0 hG0
  obtain ⟨ν,hν,hν1,_hDR810⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr810_parent hn p hp1 hp2 δ hδ
  obtain ⟨J,hJ,hratio⟩ := dr8Step3_choose_J (p:=p) H1 G0 ν hH1 hG0 hν
  refine ⟨ν,hν,hν1,J,hJ,hratio,?_⟩
  intro M ρ hM hρ s y U hU u hu T hcover hnonneg f hf htrace hfrac
  have hdata := hstep2 M ρ hM hρ s y U hU u hu hcover hnonneg f hf htrace hfrac
  rcases hdata with ⟨G,hG,hrest⟩
  refine ⟨G,hG,?_⟩
  dsimp only
  intro τ0 hτ0
  let a0 : ℝ := 2-p.val
  let k0 : ℝ := ell*Real.exp (τ0/a0)
  let hwin : ℝ := k0^a0
  let t0 : ℝ := τ0+hwin
  let t1 : ℝ := τ0+2*hwin
  let D8 : Set (PParabolic.Space n) := Metric.ball (0:PParabolic.Space n) 8
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D8 t0 t1
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    M⁻¹*Real.exp (z.2/a0)*u
      (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    (ρ*(M⁻¹*Real.exp (z.2/a0))) •
      G (y+ρ•z.1,s+T*(1-Real.exp (-z.2)))
  have hτ0pos : 0 < τ0 := hτ0
  have ha0 : 0 < a0 := by dsimp [a0]; linarith
  have hk0 : 0 < k0 := by dsimp [k0]; positivity
  have hwinpos : 0 < hwin := by dsimp [hwin]; exact Real.rpow_pos_of_pos hk0 a0
  have ht0 : 0 < t0 := by dsimp [t0]; linarith
  have ht01 : t0 < t1 := by dsimp [t0,t1]; linarith
  rcases hrest τ0 hτ0 with ⟨hbox,hE,hsections,hlarge,hslice⟩
  intro hEnergy
  have hrawQ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q v g := by
    have h := dr8Step3_rawOpen_of_full p D8 t0 t1 v g hE
    simpa [Q, D8, PParabolic.spaceTimeCylinder] using h
  have hcover' : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Icc s (s+T) ⊆ U := by
    intro z hz
    exact hcover ⟨subset_closure hz.1, hz.2⟩
  have hnonnegV0 : ∀ᵐ z ∂volume.restrict
      (({x : PParabolic.Space n | ∀ i, |x i| < 16}) ×ˢ Ioi (0:ℝ)), 0 ≤ v z := by
    obtain ⟨G',_,hposRest⟩ := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_transformed_reaction_energy
      hn p hp1 hp2 M ρ δ hM hρ hδ y s U hU u hu hcover' hnonneg
    dsimp only at hposRest
    rcases hposRest with ⟨_,hnonnegV,_,_⟩
    simpa [v, a0, T] using hnonnegV
  have hball8sub : D8 ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} := by
    intro x hx
    have hcube : x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 8 (0:PParabolic.Space n) := by
      rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num) (0:PParabolic.Space n)]
      exact hx
    intro i
    have hi := hcube i
    simpa [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, Pi.zero_apply, sub_zero] using (lt_trans hi (by norm_num : (8:ℝ)<16))
  have htimeSub : Ioo t0 t1 ⊆ Ioi (0:ℝ) := by
    intro t ht
    exact lt_trans ht0 ht.1
  have hQsub : Q ⊆
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ)) := by
    intro z hz
    exact ⟨hball8sub hz.1, htimeSub hz.2⟩
  have hnonnegQ : ∀ᵐ z ∂μ, 0 ≤ v z :=
    MeasureTheory.ae_mono (Measure.restrict_mono hQsub le_rfl) hnonnegV0
  have hEnergyJ : ∀ j < J,
      Integrable (fun z => ‖(if v z < k0/(2:ℝ)^j then -g z else 0)‖^p.val) μ ∧
      (∫ z, ‖(if v z < k0/(2:ℝ)^j then -g z else 0)‖^p.val ∂μ) ≤
        G0*(k0/(2:ℝ)^j)^p.val*μ.real univ := by
    intro j hj
    have hμeq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D8 t0 t1 = μ := by
      dsimp [μ, Q]
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,
        PParabolic.spaceTimeCylinder, Measure.prod_restrict,
        ← Measure.volume_eq_prod]
    have hVmem : MeasureTheory.MemLp v p.q μ := hμeq ▸ hE.value_memLp
    have hGmem : MeasureTheory.MemLp g p.q μ := hμeq ▸ hE.gradient_memLp
    let F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
      fun z => if v z < k0/(2:ℝ)^j then -g z else 0
    have hmask : NullMeasurableSet {z | v z < k0/(2:ℝ)^j} μ :=
      hVmem.aestronglyMeasurable.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio
    have hFsm : AEStronglyMeasurable F μ := by
      apply (hGmem.aestronglyMeasurable.neg.indicator₀ hmask).congr
      filter_upwards with z
      by_cases hz : v z < k0/(2:ℝ)^j
      · simp [F, hz]
      · simp [F, hz]
    have hFmem : MeasureTheory.MemLp F p.q μ := by
      apply hGmem.norm.mono' hFsm
      filter_upwards with z
      by_cases hz : v z < k0/(2:ℝ)^j
      · simp [F, hz, norm_neg]
      · simp [F, hz]
    have hFint : Integrable (fun z => ‖F z‖^p.val) μ := by
      simpa only [PParabolic.Exponent.q_toReal] using
        hFmem.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have h := hEnergy j
    exact ⟨by simpa [F] using hFint,
      by simpa [F, Q, μ, D8, PParabolic.spaceTimeCylinder] using h⟩
  have hlow := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr87_complete hn p (0:PParabolic.Space n) 8 t0 t1 k0 H1 G0
    (by norm_num) ht01 hk0 hH1 (by positivity) J hJ v g hrawQ hnonnegQ
    (fun j hj => by simpa [D8] using hslice j) hEnergyJ
  have hlow' : μ.real (Q ∩ {z | v z < k0/(2:ℝ)^J}) ≤ ν*μ.real univ := by
    have hlow'' : μ.real (Q ∩ {z | v z < k0/(2:ℝ)^J}) ≤
        (((2*H1)^(p.val/(p.val-1))*G0^(1/(p.val-1))/(J:ℝ))^
          ((p.val-1)/p.val))*μ.real univ := by
      simpa [Q, μ, D8, PParabolic.spaceTimeCylinder] using hlow
    exact hlow''.trans (mul_le_mul_of_nonneg_right hratio measureReal_nonneg)
  refine ⟨hE, hlarge, hslice, hrawQ, hnonnegQ, hlow',
    ⟨ell*(2:ℝ)^(-(J:ℝ)-1), rfl, by positivity⟩⟩

end Wiener.Resolutivity.Regularity
