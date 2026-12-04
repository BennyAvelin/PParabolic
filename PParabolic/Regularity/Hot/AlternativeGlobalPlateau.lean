/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.Alternative
public import PParabolic.Regularity.Hot.OneStepComposition
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal BigOperators
namespace Wiener.LocalEnergy.Hot

/-- The fixed-level global plateau starts at a good time in the first part of
the one-step interval and has duration `durB = dB/4`. The arrival clock `dB`
is distinct from the duration, and `Hh` is the structural ambient horizon. -/
private theorem exists_hot_alternative_global_plateau_construction (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C0 c0 δ α A B γ K C2 θ C6 σ c β Db Dc bb bc κ Th ϑ : ℝ,
      C0 = (2:ℝ)^((n:ℝ)+p.val)*(2:ℝ)^((n:ℝ)+1) ∧
      c0 = min ((7:ℝ)^(-((n:ℝ)+p.val))*(8:ℝ)^(-((n:ℝ)+p.val)))
        ((2:ℝ)^(-(n:ℝ)-1)*(60:ℝ)^(-((n:ℝ)+p.val))) ∧
      0 < C0 ∧ 0 < c0 ∧ 0 < δ ∧ δ < min 1 ((32*C0)⁻¹) ∧
      α = (3:ℝ)^(-((n:ℝ)+p.val))*δ ∧
      0 < A ∧ A < B ∧ 0 < γ ∧ γ < 1 ∧ (1/16:ℝ) ≤ (B-A)/(2*B+4) ∧
      K = max 2 (2/γ) ∧ max ((3:ℝ)^p.val*B) (max (2*(20:ℝ)^p.val) 2) ≤ C2 ∧ 2*(3:ℝ)^p.val*B ≤ C2 ∧
      0 < θ ∧ C6 = (2*p.val-1+Real.log (2*K^(p.val-2))/Real.log 2)/p.val ∧
      σ = 1/(2*(Real.log K/Real.log 2+θ*C6)) ∧ 0 < σ ∧
      0 < c ∧ c ≤ 1 ∧ β = min (1/10) ((15:ℝ)^(-((n:ℝ)+p.val))*δ) ∧
      0 < Db ∧ 0 < Dc ∧ 0 < bb ∧ 0 < bc ∧ 0 < κ ∧
      Th = 2*((2:ℝ)^p.val+3+max Db Dc+1) ∧
      0 < ϑ ∧ ϑ ≤ min (min bb bc/2) ((κ*(4:ℝ)^p.val/(2*Th))^(1/(p.val-2))) ∧
      ∃ Tb Tβ μo μhat dB durB bB Hh κH ϑH : ℝ,
        Tb = (2:ℝ)^p.val+3 ∧ 0 < β ∧ β < 1 ∧
        0 < Tβ ∧ 0 < μo ∧ μhat = (1/2:ℝ)*min μo 1 ∧
        0 < μhat ∧ μhat ≤ 1/2 ∧
        dB = Tβ*(1/2:ℝ)^(2-p.val)*(2:ℝ)^p.val ∧
        0 < dB ∧ durB = dB/4 ∧ 0 < durB ∧
        bB = μhat/2 ∧ 0 < bB ∧ 0 < dB/2 ∧
        Hh = max Th (Tb+dB+1) ∧
        Th ≤ Hh ∧ Tb+dB < Hh ∧ 0 < Hh ∧
        0 < κH ∧ 0 < ϑH ∧
        ϑH ≤ min (min bb bc/2) ((κH*(4:ℝ)^p.val/(2*Hh))^(1/(p.val-2))) ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Hh)) u G ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Hh)), 0 ≤ u z) ∧
        MemLp u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Hh))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8) 0 (2*Hh) u G ∧
        ∀ r : ℝ, 0 < r → r < 8 → ∀ τ ∈ Ioo 0 (2*Hh),
          MemLp (fun x => u (x,τ)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,τ)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r))) (𝓝[Ioo 0 (2*Hh)] τ) (𝓝 0)) →
      ∀ k s0 : ℝ, (8:ℝ)^(1/σ) < k → s0 ∈ Ioo 0 ((2:ℝ)^p.val) →
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u s0 →
      ENNReal.ofReal (8*k^(-σ))*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) <
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | 8*k^(1+σ) < u (x,s0)} →
      let L := c*k^(2-p.val-(2*p.val-1)*σ)
      let ρ1 := (c/C2)^(1/p.val)*k^(-(2*p.val-1)*σ/p.val)
      let t1 := s0+L/2
      let ki := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K
      let ρi := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p.val ρ1 K
      let qi := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p.val k K ρ1
      let ℓ := fun i => L/2+C2*∑ j ∈ Finset.Icc 1 (i-1), qi j
      let Q := fun i => PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ Ioo t1 (t1+ℓ i)
      let E := fun i => Q i ∩ {z | ki i < u z}
      let D := fun i => Q i ∩ ⋃ z ∈ Q i, ⋃ r ∈ Ioo 0 (ρi i),
        ⋃ (_ : ENNReal.ofReal δ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 r ×ˢ
          Ioo (z.2-(ki i)^(2-p.val)*r^p.val) (z.2+(ki i)^(2-p.val)*r^p.val)) <
          volume (E i ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r) ×ˢ
          Ioo (z.2-(ki i)^(2-p.val)*(3*r)^p.val) (z.2+(ki i)^(2-p.val)*(3*r)^p.val)))),
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r) ×ˢ
          Ioo (z.2-(ki i)^(2-p.val)*(3*r)^p.val) (z.2+(ki i)^(2-p.val)*(3*r)^p.val)
      let concentrated := fun i => ∃ (y : PParabolic.Space n) (t : ℝ) (w : PParabolic.Space n × ℝ),
        w ∈ Q i ∧ max (PParabolic.spatialLength (y-w.1))
          ((ki i)^((p.val-2)/p.val)*|t-w.2|^(1/p.val)) < 6*ρi i ∧
        ENNReal.ofReal (c0*δ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i) ×ˢ
          Ioo (t-qi i) (t+qi i)) ≤
          volume (E i ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i) ×ˢ Ioo (t-qi i) (t+qi i)))
      let global := fun i => D i = Q i ∧
        ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p.val))*δ)*volume (Q i) ≤ volume (E i)
      let I := Nat.ceil (σ*Real.log k/Real.log 2)
      1 ≤ I ∧
      (∀ i : ℕ, 1 ≤ i → t1+ℓ i < Tb) ∧
      ((∀ j : ℕ, 1 ≤ j → j < I → 2*volume (E j) ≤ volume (E (j+1))) →
        (2:ℝ≥0∞)^(I-1)*ENNReal.ofReal (k^(-σ))*volume (Q 1) ≤ volume (E I) ∧
        ENNReal.ofReal (1/2:ℝ)*volume (Q 1) ≤ volume (E I) ∧
        ENNReal.ofReal (1/10:ℝ)*volume (Q I) ≤
          ENNReal.ofReal (1/2:ℝ)*volume (Q 1) ∧
        ENNReal.ofReal (1/10:ℝ)*volume (Q I) ≤ volume (E I)) ∧
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ I ∧
        ((global i ∨ (i = I ∧ ∀ j : ℕ, 1 ≤ j → j < I →
          2*volume (E j) ≤ volume (E (j+1)))) ∨ concentrated i)) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ I →
        (global i ∨ (i = I ∧ ∀ j : ℕ, 1 ≤ j → j < I →
          2*volume (E j) ≤ volume (E (j+1)))) →
        (i:ℝ)-1 ≤ σ*Real.log k/Real.log 2 ∧
        k^(1-σ*Real.log K/Real.log 2) ≤ ki i ∧ 1 ≤ ki i ∧
        ∃ τ ∈ Ioo t1 (t1+ℓ i),
          τ ∈ Ioo 0 Tb ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
          ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
            volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | ki i < u (x,τ)} ∧
          ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2) ≤
            volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | (1/2:ℝ) < u (x,τ)} ∧
          Ioo (τ+dB/2) (τ+dB) ⊆ Ioo 0 (2*Hh) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ
            Ioo (τ+dB/2) (τ+dB)), μo/2 ≤ u z) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ
            Ioo (τ+dB/2) (τ+dB)), bB ≤ u z) ∧
          (∀ t ∈ Ioo (τ+dB/2) (τ+dB),
            ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bB < u (x,t)) ∧
          ∃ t ∈ Ioo (τ+dB/2) (τ+3*dB/4),
            PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧ t < Tb+dB ∧
            (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bB < u (x,t)) ∧
            Icc t (t+durB) ⊆ Ioo (τ+dB/2) (τ+dB) ∧
            Icc t (t+durB) ⊆ Ioo 0 (2*Hh) ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ
              Icc t (t+durB)), μo/2 ≤ u z) ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4 ×ˢ
              Icc t (t+durB)), bB ≤ u z) ∧
            (∀ s ∈ Icc t (t+durB),
              ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 4), bB < u (x,s))) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ
        Ioo Th (2*Th)), ϑ ≤ u z) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 2 ×ˢ
        Ioo Hh (2*Hh)), ϑH ≤ u z) := by
  classical
  obtain ⟨C0,c0,δ,α,A,B,γ,K,C2,θ,C6,σ,c,β,Db,Dc,bb,bc,κ,Th,ϑ,hpackedHotConstants⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_hot_alternative_construction n hn p hp
  rcases hpackedHotConstants with
    ⟨hC0eq,hc0eq,hC0,hc0,hδ,hδlt,hα,hA,hAB,hγ,hγlt,hcharge16,
      hK,hC2,hC2double,hθ,hC6eq,hσeq,hσpos,hc,hc1,hβeq,
      hDb,hDc,hbb,hbc,hκ,hTheq,hϑ,hϑle,hOld⟩
  have hβpos : 0 < β := by
    rw [hβeq]
    apply lt_min <;> positivity
  have hβlt : β < 1 := by
    have hβ10 : β ≤ (1/10:ℝ) := by rw [hβeq]; exact min_le_left _ _
    linarith only [hβ10]
  obtain ⟨_a,_ha,Tδ,μoFun,μhatFun,_μstar,_θstar,_hμstar,_hθstar,
      hStepParams,_hθStep,hExpanded⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_scaled_one_step_expansion_with_lebesgue_time n hn p hp
  let αβ : {x : ℝ // x ∈ Ioo (0:ℝ) 1} := ⟨β,⟨hβpos,hβlt⟩⟩
  let Tβ : ℝ := Tδ αβ
  let μo : ℝ := μoFun αβ
  let μhat : ℝ := μhatFun αβ
  have hTβ : 0 < Tβ := (hStepParams αβ).1
  have hμo : 0 < μo := (hStepParams αβ).2.1
  have hμhatEq : μhat = (1/2:ℝ)*min μo 1 := (hStepParams αβ).2.2.1
  have hμhat : 0 < μhat := (hStepParams αβ).2.2.2.1
  have hμhatle : μhat ≤ 1/2 := (hStepParams αβ).2.2.2.2
  let Tb : ℝ := (2:ℝ)^p.val+3
  let dB : ℝ := Tβ*(1/2:ℝ)^(2-p.val)*(2:ℝ)^p.val
  let durB : ℝ := dB/4
  let bB : ℝ := μhat/2
  let Hh : ℝ := max Th (Tb+dB+1)
  obtain ⟨κH,hκH,hSyncH⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_hot_source_terminal_persistence_source n hn p hp
  let ϑH : ℝ := min (min bb bc/2)
    ((κH*(4:ℝ)^p.val/(2*Hh))^(1/(p.val-2)))
  have hThpos : 0 < Th := by rw [hTheq]; positivity
  have hTbpos : 0 < Tb := by dsimp [Tb]; positivity
  have hdBpos : 0 < dB := by dsimp [dB]; positivity
  have hdurBpos : 0 < durB := by dsimp [durB]; positivity
  have hbBpos : 0 < bB := by dsimp [bB]; positivity
  have hHhpos : 0 < Hh := lt_of_lt_of_le hThpos (le_max_left _ _)
  have hThHh : Th ≤ Hh := le_max_left _ _
  have hTbHh : Tb+dB < Hh := by
    have h : Tb+dB+1 ≤ Hh := le_max_right _ _
    linarith only [h]
  have hκHpos : 0 < κH := hκH
  have hratio : 0 < κH*(4:ℝ)^p.val/(2*Hh) := by positivity
  have hfloorbase : 0 < min bb bc := lt_min hbb hbc
  have hϑHpos : 0 < ϑH := by
    dsimp [ϑH]
    apply lt_min
    · exact div_pos hfloorbase (by norm_num)
    · exact Real.rpow_pos_of_pos hratio _
  have hϑHle : ϑH ≤ min (min bb bc/2)
      ((κH*(4:ℝ)^p.val/(2*Hh))^(1/(p.val-2))) := le_of_eq rfl
  have hϑHfirst : ϑH ≤ (min bb bc)/2 := hϑHle.trans (min_le_left _ _)
  have hϑHclock := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_terminal_small_level_clock_source p.val κH Hh ϑH
    hp hκHpos hHhpos hϑHpos (hϑHle.trans (min_le_right _ _))
  refine ⟨C0,c0,δ,α,A,B,γ,K,C2,θ,C6,σ,c,β,Db,Dc,bb,bc,κ,Th,ϑ,
    ?_⟩
  refine ⟨hC0eq,hc0eq,hC0,hc0,hδ,hδlt,hα,hA,hAB,hγ,hγlt,hcharge16,
    hK,hC2,hC2double,hθ,hC6eq,hσeq,hσpos,hc,hc1,hβeq,
    hDb,hDc,hbb,hbc,hκ,hTheq,hϑ,hϑle,?_
  ⟩
  refine ⟨Tb,Tβ,μo,μhat,dB,durB,bB,Hh,κH,ϑH,?_
  ⟩
  refine ⟨rfl,hβpos,hβlt,hTβ,hμo,hμhatEq,hμhat,hμhatle,rfl,
    hdBpos,rfl,hdurBpos,rfl,hbBpos,by linarith only [hdBpos],rfl,
    hThHh,hTbHh,hHhpos,hκHpos,hϑHpos,hϑHle,?_
  ⟩
  intro u G hdataH k s0 hk hs0 hLeb hseed
  rcases hdataH with ⟨hweakH,hnonnegH,htopH,hpathsH,hsliceH⟩
  have h2ThH : 2*Th ≤ 2*Hh :=
    mul_le_mul_of_nonneg_left hThHh (by norm_num)
  have htimeSub : Ioo (0:ℝ) (2*Th) ⊆ Ioo 0 (2*Hh) := by
    intro t ht
    exact ⟨ht.1,lt_of_lt_of_le ht.2 h2ThH⟩
  have hdomain : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8 ×ˢ Ioo 0 (2*Th) ⊆
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 ×ˢ Ioo 0 (2*Hh) := prod_mono subset_rfl htimeSub
  have hweakTh : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8 ×ˢ Ioo 0 (2*Th)) u G :=
    hweakH.restrict_open hdomain ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _).prod isOpen_Ioo)
  have hnonnegTh : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8 ×ˢ Ioo 0 (2*Th)), 0 ≤ u z :=
    hnonnegH.filter_mono (ae_mono (Measure.restrict_mono hdomain le_rfl))
  have htopTh : MemLp u ∞
      (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8 ×ˢ Ioo 0 (2*Th))) :=
    htopH.mono_measure (Measure.restrict_mono hdomain le_rfl)
  have hpathsTh : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8) 0 (2*Th) u G := by
    intro D ho hb hDc hD8 a c ha hac hc
    exact hpathsH D ho hb hDc hD8 a c ha hac (lt_of_lt_of_le hc h2ThH)
  have hsliceTh : ∀ R : ℝ, 0 < R → R < 8 → ∀ t ∈ Ioo 0 (2*Th),
      MemLp (fun x => u (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) R)) ∧
      Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,t)) 2
        (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) R)))
        (𝓝[Ioo 0 (2*Th)] t) (𝓝 0) := by
    intro R hR hR8 t ht
    have htH : t ∈ Ioo 0 (2*Hh) := htimeSub ht
    rcases hsliceH R hR hR8 t htH with ⟨hm,hlim⟩
    have hlim' := hlim.mono_left
      (nhdsWithin_mono _ (show Ioo 0 (2*Th) ⊆ Ioo 0 (2*Hh) from htimeSub))
    exact ⟨hm,hlim'⟩
  have hdataTh :
      PParabolic.IsWeakSupersolutionWith p
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8 ×ˢ Ioo 0 (2*Th)) u G ∧
        (∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8 ×ˢ Ioo 0 (2*Th)), 0 ≤ u z) ∧
        MemLp u ∞ (volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8 ×ˢ Ioo 0 (2*Th))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
          (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 8) 0 (2*Th) u G ∧
        (∀ R : ℝ, 0 < R → R < 8 → ∀ t ∈ Ioo 0 (2*Th),
          MemLp (fun x => u (x,t)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) R)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun x => u (x,a)-u (x,t)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) R)))
            (𝓝[Ioo 0 (2*Th)] t) (𝓝 0)) :=
    ⟨hweakTh,hnonnegTh,htopTh,hpathsTh,hsliceTh⟩
  have hOldResult := hOld u G hdataTh k s0 hk hs0 hLeb hseed
  rcases hOldResult with ⟨_hlocalExpansion,hOldRest⟩
  dsimp only at hOldRest
  rcases hOldRest with ⟨_hseedInterval,hMass,hClock,hRhoPow,hSchedule,
    _hstep,_hdelayed,_hOldTerminalMass,hGlobalOld,hConcentrated,hExitOld,
    hPlateauSync,hFinalTh⟩
  let L := c*k^(2-p.val-(2*p.val-1)*σ)
  let ρ1 := (c/C2)^(1/p.val)*k^(-(2*p.val-1)*σ/p.val)
  let t1 := s0+L/2
  let ki := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationLevel k K
  let ρi := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationRadius p.val ρ1 K
  let qi := PParabolic.Regularity.Internal.LocalEnergy.Hot.hotIterationClock p.val k K ρ1
  let ℓ := fun i => L/2+C2*∑ j ∈ Finset.Icc 1 (i-1), qi j
  let Q := fun i => PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2 ×ˢ Ioo t1 (t1+ℓ i)
  let E := fun i => Q i ∩ {z | ki i < u z}
  let D := fun i => Q i ∩ ⋃ z ∈ Q i, ⋃ r ∈ Ioo 0 (ρi i),
    ⋃ (_ : ENNReal.ofReal δ*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 r ×ˢ
      Ioo (z.2-(ki i)^(2-p.val)*r^p.val) (z.2+(ki i)^(2-p.val)*r^p.val)) <
      volume (E i ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r) ×ˢ
        Ioo (z.2-(ki i)^(2-p.val)*(3*r)^p.val) (z.2+(ki i)^(2-p.val)*(3*r)^p.val)))),
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall z.1 (3*r) ×ˢ
      Ioo (z.2-(ki i)^(2-p.val)*(3*r)^p.val) (z.2+(ki i)^(2-p.val)*(3*r)^p.val)
  let concentrated := fun i => ∃ (y : PParabolic.Space n) (t : ℝ) (w : PParabolic.Space n × ℝ),
    w ∈ Q i ∧ max (PParabolic.spatialLength (y-w.1))
      ((ki i)^((p.val-2)/p.val)*|t-w.2|^(1/p.val)) < 6*ρi i ∧
    ENNReal.ofReal (c0*δ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i) ×ˢ Ioo (t-qi i) (t+qi i)) ≤
      volume (E i ∩ (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (ρi i) ×ˢ Ioo (t-qi i) (t+qi i)))
  let global := fun i => D i = Q i ∧
    ENNReal.ofReal ((15:ℝ)^(-((n:ℝ)+p.val))*δ)*volume (Q i) ≤ volume (E i)
  let I := Nat.ceil (σ*Real.log k/Real.log 2)
  have hkpos : 0 < k := by
    have h8 : 0 < (8:ℝ)^(1/σ) := Real.rpow_pos_of_pos (by norm_num) _
    linarith only [h8,hk]
  have hLpos : 0 < L := by
    dsimp [L]
    positivity
  have ht1pos : 0 < t1 := by
    dsimp [t1]
    exact add_pos hs0.1 (half_pos hLpos)
  have hkone : 1 < k :=
    (Real.one_lt_rpow (by norm_num : (1:ℝ)<8) (one_div_pos.mpr hσpos)).trans hk
  have hI : 1 ≤ I := by
    rcases hExitOld with ⟨i,hi,hiI,_⟩
    omega
  have htimeBound : ∀ i : ℕ, 1 ≤ i → t1+ℓ i < Tb := by
    intro i hi
    have hs := hSchedule i hi
    exact hs.2.2.2.1.trans_le hs.2.2.2.2.1
  have hterminalMass :
      ∀ hdouble : ∀ j : ℕ, 1 ≤ j → j < I → 2*volume (E j) ≤ volume (E (j+1)),
        (2:ℝ≥0∞)^(I-1)*ENNReal.ofReal (k^(-σ))*volume (Q 1) ≤ volume (E I) ∧
        ENNReal.ofReal (1/2:ℝ)*volume (Q 1) ≤ volume (E I) ∧
        ENNReal.ofReal (1/10:ℝ)*volume (Q I) ≤
          ENNReal.ofReal (1/2:ℝ)*volume (Q 1) ∧
        ENNReal.ofReal (1/10:ℝ)*volume (Q I) ≤ volume (E I) := by
    intro hdouble
    obtain ⟨hI',hcoef⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_doubling_coefficient_source k σ hkone hσpos
    have hiter := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_doubling_iterate_source I (fun j => volume (E j))
      (ENNReal.ofReal (k^(-σ))*volume (Q 1)) hI' hMass hdouble
    have hfirst : (2:ℝ≥0∞)^(I-1)*ENNReal.ofReal (k^(-σ))*volume (Q 1) ≤
        volume (E I) := by
      simpa only [mul_assoc] using hiter
    have hsecond : ENNReal.ofReal (1/2:ℝ)*volume (Q 1) ≤ volume (E I) := by
      calc
        ENNReal.ofReal (1/2:ℝ)*volume (Q 1) ≤
            ((2:ℝ≥0∞)^(I-1)*ENNReal.ofReal (k^(-σ)))*volume (Q 1) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (2:ℝ≥0∞)^(I-1)*(ENNReal.ofReal (k^(-σ))*volume (Q 1)) := by ring
        _ ≤ volume (E I) := hiter
    have hbudget : volume (Q I) ≤ 5*volume (Q 1) := by
      have hs1 : ℓ 1 = L/2 := by
        simp only [ℓ,Nat.sub_self,Finset.Icc_eq_empty_of_lt (by norm_num : (0:ℕ)<1),
          Finset.sum_empty,mul_zero,add_zero]
      rw [show Q I = PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2 ×ˢ Ioo t1 (t1+ℓ I) by rfl,
        show Q 1 = PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2 ×ˢ Ioo t1 (t1+ℓ 1) by rfl,hs1]
      exact PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_rectangle_volume_ratio_source _ t1 (ℓ I) (L/2)
        (by positivity) ((hSchedule I hI').2.2.1).le
    have hthird : ENNReal.ofReal (1/10:ℝ)*volume (Q I) ≤
        ENNReal.ofReal (1/2:ℝ)*volume (Q 1) := by
      calc
        _ ≤ ENNReal.ofReal (1/10:ℝ)*(5*volume (Q 1)) :=
          mul_le_mul_of_nonneg_left hbudget (by positivity)
        _ = ENNReal.ofReal (1/2:ℝ)*volume (Q 1) := by
          rw [← mul_assoc]
          have h5 : (5:ENNReal) = ENNReal.ofReal 5 := by norm_num
          rw [h5, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ (1/10:ℝ))]
          congr 1
          norm_num
    have hfourth := PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_terminal_mass_from_doubling_source I (fun j => volume (E j))
      (k^(-σ)) (volume (Q 1)) (volume (Q I)) hI' hcoef hMass
      (by simpa only [mul_comm] using hbudget) hdouble
    exact ⟨hfirst,hsecond,hthird,hfourth⟩
  have hglobalNew :
      ∀ i : ℕ, 1 ≤ i → i ≤ I →
        (global i ∨ (i = I ∧ ∀ j : ℕ, 1 ≤ j → j < I →
          2*volume (E j) ≤ volume (E (j+1)))) →
        (i:ℝ)-1 ≤ σ*Real.log k/Real.log 2 ∧
        k^(1-σ*Real.log K/Real.log 2) ≤ ki i ∧ 1 ≤ ki i ∧
        ∃ τ ∈ Ioo t1 (t1+ℓ i),
          τ ∈ Ioo 0 Tb ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
          ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2) ≤
            volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | ki i < u (x,τ)} ∧
          ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2) ≤
            volume {x : PParabolic.Space n | x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2 ∧
            (1/2:ℝ) < u (x,τ)} ∧
          Ioo (τ+dB/2) (τ+dB) ⊆ Ioo 0 (2*Hh) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 4 ×ˢ
            Ioo (τ+dB/2) (τ+dB)), μo/2 ≤ u z) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 4 ×ˢ
            Ioo (τ+dB/2) (τ+dB)), bB ≤ u z) ∧
          (∀ t ∈ Ioo (τ+dB/2) (τ+dB),
            ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 4), bB < u (x,t)) ∧
          ∃ t ∈ Ioo (τ+dB/2) (τ+3*dB/4),
            PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧ t < Tb+dB ∧
            (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 4), bB < u (x,t)) ∧
            Icc t (t+durB) ⊆ Ioo (τ+dB/2) (τ+dB) ∧
            Icc t (t+durB) ⊆ Ioo 0 (2*Hh) ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 4 ×ˢ Icc t (t+durB)),
              μo/2 ≤ u z) ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 4 ×ˢ Icc t (t+durB)),
              bB ≤ u z) ∧
            (∀ s ∈ Icc t (t+durB),
              ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 4), bB < u (x,s)) := by
    intro i hi hiI hstop
    obtain ⟨⟨τ,hτ,hτLeb,hden⟩,hlevel,hki,hOldPlateau⟩ :=
      hGlobalOld i hi hiI hstop
    have hiReal : (i:ℝ)-1 ≤ σ*Real.log k/Real.log 2 := by
      have hx : 0 ≤ σ*Real.log k/Real.log 2 :=
        div_nonneg (mul_nonneg (le_of_lt hσpos)
          (le_of_lt (Real.log_pos hkone))) (le_of_lt (Real.log_pos (by norm_num)))
      have hceil : (Nat.ceil (σ*Real.log k/Real.log 2):ℝ) <
          σ*Real.log k/Real.log 2+1 := Nat.ceil_lt_add_one hx
      have hiCast : (i:ℝ) ≤ (I:ℝ) := by exact_mod_cast hiI
      calc
        (i:ℝ)-1 ≤ (I:ℝ)-1 := sub_le_sub_right hiCast 1
        _ = (Nat.ceil (σ*Real.log k/Real.log 2):ℝ)-1 := rfl
        _ ≤ σ*Real.log k/Real.log 2 := by linarith only [hceil]
    have hτTb : τ ∈ Ioo 0 Tb := by
      exact ⟨ht1pos.trans hτ.1,
        (hτ.2.trans (hSchedule i hi).2.2.2.1).trans_le
          (hSchedule i hi).2.2.2.2.1⟩
    have hdenHalf : ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2) ≤
        volume {x : PParabolic.Space n | x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2 ∧
            (1/2:ℝ) < u (x,τ)} := by
      apply hden.trans
      apply measure_mono
      intro x hx
      exact ⟨hx.1,by linarith only [hki,hx.2]⟩
    have htraceB : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p τ (τ+dB) u G := by
      apply PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_source_has_bounded_energy_trace_le_source hn p hp (2*Hh)
        u G hweakH hnonnegH htopH hpathsH hsliceH τ (τ+dB)
      · exact hτTb.1
      · exact lt_add_of_pos_right _ hdBpos
      · have hτend : τ+dB < Tb+dB := by linarith only [hτTb.2]
        have hHend : τ+dB < Hh := lt_trans hτend hTbHh
        have hHbound : Hh ≤ 2*Hh := by linarith only [hHhpos]
        exact le_trans (le_of_lt hHend) hHbound
    have hseedHalf :
        ENNReal.ofReal β*volume
          {x : PParabolic.Space n | PParabolic.spatialLength (x-(0:PParabolic.Space n)) < 2} ≤
        volume {x : PParabolic.Space n |
          PParabolic.spatialLength (x-(0:PParabolic.Space n)) < 2 ∧ (1/2:ℝ) < u (x,τ)} := by
      exact hdenHalf
    have hball8 :
        {x : PParabolic.Space n | PParabolic.spatialLength (x-(0:PParabolic.Space n)) < 4*2} ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength x < 8} := by
      intro x hx
      simpa only [sub_zero,show (4:ℝ)*2=8 by norm_num] using hx
    have hwindow : τ+Tβ*(1/2:ℝ)^(2-p.val)*(2:ℝ)^p.val ≤ τ+dB := by
      dsimp [dB]
      exact le_rfl
    have hstepResult := hExpanded αβ τ (τ+dB) u G htraceB 0 2 (1/2:ℝ) τ
      (by norm_num) (by norm_num) ⟨le_rfl,lt_add_of_pos_right _ hdBpos⟩ hball8 hwindow hseedHalf
    have hJsub : Ioo (τ+dB/2) (τ+dB) ⊆ Ioo 0 (2*Hh) := by
      intro s hs
      have hHend : τ+dB < Hh := by linarith only [hτTb.2,hTbHh]
      have hHlt : Hh < 2*Hh := by linarith only [hHhpos]
      exact ⟨by linarith only [hτTb.1,hdBpos,hs.1],
        lt_trans hs.2 (lt_trans hHend hHlt)⟩
    have hJfirstSub :
        Ioo (τ+dB/2) (τ+3*dB/4) ⊆ Ioo (τ+dB/2) (τ+dB) := by
      intro s hs
      exact ⟨hs.1,by linarith only [hs.2,hdBpos]⟩
    have hJfirstSource :
        Ioo (τ+dB/2) (τ+3*dB/4) ⊆ Ioo 0 (2*Hh) :=
      hJfirstSub.trans hJsub
    have hgoodAE := PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_ae_isLebesgueTime p hweakH.1 subset_rfl
    have hgoodFirst : ∀ᵐ s ∂volume.restrict
        (Ioo (τ+dB/2) (τ+3*dB/4)), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u s :=
      ae_mono (Measure.restrict_mono_set volume hJfirstSource) hgoodAE
    have hJfirstpos : 0 < volume (Ioo (τ+dB/2) (τ+3*dB/4)) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith only [hdBpos])
    have hJfirstne : volume (Ioo (τ+dB/2) (τ+3*dB/4)) ≠ 0 :=
      ne_of_gt hJfirstpos
    obtain ⟨t,ht,hLebt⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hJfirstne hgoodFirst
    have hJmem : t ∈ Ioo (τ+dB/2) (τ+dB) := hJfirstSub ht
    have htTb : t < Tb+dB := by linarith only [ht.2,hτTb.2,hdBpos]
    have hclosedJ : Icc t (t+durB) ⊆ Ioo (τ+dB/2) (τ+dB) := by
      intro s hs
      refine ⟨lt_of_lt_of_le ht.1 hs.1,?_⟩
      have hdur : durB=dB/4 := rfl
      rw [hdur] at hs
      linarith only [ht.2,hs.2]
    have hclosedSource : Icc t (t+durB) ⊆ Ioo 0 (2*Hh) :=
      hclosedJ.trans hJsub
    have hball4 :
        {x : PParabolic.Space n | PParabolic.spatialLength (x-(0:PParabolic.Space n)) < 2*2} =
          PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 := by
      simp only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,show (2:ℝ)*2=4 by norm_num]
    have horderJ : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ×ˢ Ioo (τ+dB/2) (τ+dB)),
        μo/2 ≤ u z := by
      simpa only [hball4,dB,Tβ,μo,
        show μoFun αβ*(1/2:ℝ)=μoFun αβ/2 by ring] using hstepResult.1
    have hstrictSlices : ∀ s ∈ Ioo (τ+dB/2) (τ+dB),
        ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4), bB < u (x,s) := by
      intro s hs
      simpa only [hball4,dB,Tβ,bB,μhat,
        show μhatFun αβ*(1/2:ℝ)=μhatFun αβ/2 by ring] using hstepResult.2.1 s hs
    have horderClosed : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ×ˢ Icc t (t+durB)), μo/2 ≤ u z :=
      horderJ.filter_mono (ae_mono (Measure.restrict_mono_set volume
        (prod_mono subset_rfl hclosedJ)))
    have hbBmu : bB ≤ μo/2 := by
      change μhat/2 ≤ μo/2
      rw [hμhatEq]
      have hm := min_le_left μo 1
      linarith only [hm,hμo]
    have hbBOrder : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ×ˢ Ioo (τ+dB/2) (τ+dB)), bB ≤ u z := by
      filter_upwards [horderJ] with z hz
      exact hbBmu.trans hz
    have hbBClosed : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4 ×ˢ Icc t (t+durB)), bB ≤ u z := by
      filter_upwards [horderClosed] with z hz
      exact hbBmu.trans hz
    have hstrictClosed : ∀ s ∈ Icc t (t+durB),
        ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4), bB < u (x,s) := by
      intro s hs
      exact hstrictSlices s (hclosedJ hs)
    have hstrictT : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 4), bB < u (x,t) :=
      hstrictSlices t hJmem
    have hbranchOutput :
        ∃ τ ∈ Ioo t1 (t1+ℓ i),
          τ ∈ Ioo 0 Tb ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
          ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2) ≤
            volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 | ki i < u (x,τ)} ∧
          ENNReal.ofReal β*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2) ≤
            volume {x : PParabolic.Space n | x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0:PParabolic.Space n) 2 ∧
            (1/2:ℝ) < u (x,τ)} ∧
          Ioo (τ+dB/2) (τ+dB) ⊆ Ioo 0 (2*Hh) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 4 ×ˢ
            Ioo (τ+dB/2) (τ+dB)), μo/2 ≤ u z) ∧
          (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 4 ×ˢ
            Ioo (τ+dB/2) (τ+dB)), bB ≤ u z) ∧
          (∀ s ∈ Ioo (τ+dB/2) (τ+dB),
            ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 4), bB < u (x,s)) ∧
          ∃ t ∈ Ioo (τ+dB/2) (τ+3*dB/4),
            PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧ t < Tb+dB ∧
            (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 4), bB < u (x,t)) ∧
            Icc t (t+durB) ⊆ Ioo (τ+dB/2) (τ+dB) ∧
            Icc t (t+durB) ⊆ Ioo 0 (2*Hh) ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 4 ×ˢ Icc t (t+durB)),
              μo/2 ≤ u z) ∧
            (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 4 ×ˢ Icc t (t+durB)),
              bB ≤ u z) ∧
            (∀ s ∈ Icc t (t+durB),
              ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 4), bB < u (x,s)) := by
      refine ⟨τ,hτ,hτTb,hτLeb,hden,hdenHalf,hJsub,horderJ,hbBOrder,hstrictSlices,
        t,ht,hLebt,htTb,hstrictT,hclosedJ,hclosedSource,horderClosed,hbBClosed,
        hstrictClosed⟩
    exact ⟨hiReal,hlevel,hki,hbranchOutput⟩
  refine ⟨hI,htimeBound,hterminalMass,?_,hglobalNew,hFinalTh,?_⟩
  · rcases hExitOld with ⟨i,hi,hiI,hcase⟩
    rcases hcase with hglobalOut | hconcentratedOut
    · exact ⟨i,hi,hiI,Or.inl hglobalOut.1⟩
    · exact ⟨i,hi,hiI,Or.inr hconcentratedOut.1⟩
  · rcases hPlateauSync with ⟨s,hs,hsLeb,_hArrival,hfloor⟩
    rcases hfloor with ⟨hfloor,_hThClock⟩
    have hsH : s ∈ Ioo 0 Hh := ⟨hs.1,lt_of_lt_of_le hs.2 hThHh⟩
    have htwice : 2*ϑH ≤ min bb bc := by linarith only [hϑHfirst]
    exact hSyncH Hh s ϑH (min bb bc) u G hHhpos hϑHpos hsH
      hϑHclock htwice ⟨hweakH,hnonnegH,htopH,hpathsH,hsliceH⟩ hfloor


end Wiener.LocalEnergy.Hot
