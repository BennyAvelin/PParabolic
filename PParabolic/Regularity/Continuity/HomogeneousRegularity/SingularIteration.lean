/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.RawOscillationSource
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.Predicate
public import PParabolic.Regularity.Degenerate.GeneralPositiveSetExpansion
public import PParabolic.Regularity.Degenerate.InitialTraceQuarterExpansion
public import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Equation.Weak.Trace.LocalPath
public import PParabolic.Equation.Evolution.TruncationDissipativity
public import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

/-- Singular fixed-top iteration, with the source outer ball and terminal receiver distinct. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.exists_singular_fixed_top_iteration {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (_hpHigh : p.val < 2) :
    ∃ K θ σ q : ℝ, 0 < K ∧ θ ∈ Ioo 0 1 ∧ 0 < σ ∧ 8*σ < 1 ∧
      θ^(2-p.val)*σ^p.val < 1/2 ∧
      q=p.val+(2-p.val)*Real.log θ/Real.log σ ∧ 1 < q ∧
    ∀ (R0 ω0 top : ℝ) (x : PParabolic.Space n), 0 < R0 → 0 < ω0 →
    let R := fun j : ℕ => σ^j*R0
    let ω := fun j : ℕ => θ^j*ω0
    let H := fun j : ℕ => K*(ω j)^(2-p.val)*(R j)^p.val
    let B := fun r : ℝ => {y : PParabolic.Space n | PParabolic.spatialLength (y-x) < r}
    ∀ U : Set (PParabolic.Space n × ℝ), IsOpen U →
    closure (B (8*R0)) ×ˢ Icc (top-H 0) top ⊆ U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G →
    (∀ᵐ z ∂volume.restrict U, |u z| ≤ ω0/2) →
    ∃ l h : ℕ → ℝ, (∀ j, h j-l j=ω j) ∧
      (∀ j, l j ≤ l (j+1) ∧ h (j+1) ≤ h j) ∧
      (∀ j, ∀ᵐ z ∂volume.restrict (B (8*R j) ×ˢ Ioo (top-H j) top),
        l j ≤ u z ∧ u z ≤ h j) ∧
      (∀ j, B (8*R (j+1)) ×ˢ Ioo (top-H (j+1)) top ⊆
        B (R j) ×ˢ Ioo (top-H j/2) top) ∧
      (∀ j, H j=K*ω0^(2-p.val)*R0^p.val*σ^((j:ℝ)*q)) := by
  obtain ⟨K, ε, hK, hε, hGain⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_raw_singular_improved_side _hn p _hpLow _hpHigh
  let θ : ℝ := 1 - ε
  let σ : ℝ := 1/16
  let q : ℝ := p.val + (2-p.val)*Real.log θ/Real.log σ
  have hθ : θ ∈ Ioo 0 1 := by
    constructor
    · dsimp [θ]
      linarith [hε.2]
    · dsimp [θ]
      linarith [hε.1]
  have hθexp : 0 < 2-p.val := sub_pos.mpr _hpHigh
  have hσ : 0 < σ := by norm_num [σ]
  have hσlt : σ < 1 := by norm_num [σ]
  have h8σ : 8*σ < 1 := by norm_num [σ]
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ.1 hθ.2
  have hlogσ : Real.log σ < 0 := Real.log_neg hσ hσlt
  have hlogσne : Real.log σ ≠ 0 := hlogσ.ne
  have hratio : 0 < Real.log θ / Real.log σ := div_pos_of_neg_of_neg hlogθ hlogσ
  have hq : 1 < q := by
    dsimp [q]
    have hterm := mul_pos hθexp hratio
    have hterm' : 0 < (2-p.val)*Real.log θ/Real.log σ := by
      have heq : (2-p.val)*Real.log θ/Real.log σ =
          (2-p.val)*(Real.log θ/Real.log σ) := by
        field_simp [hlogσne]
      rw [heq]
      exact hterm
    calc
      1 < p.val := p.one_lt
      _ < p.val + (2-p.val)*Real.log θ/Real.log σ := lt_add_of_pos_right _ hterm'
  have hqlog : q*Real.log σ = p.val*Real.log σ+(2-p.val)*Real.log θ := by
    dsimp [q]
    field_simp [hlogσne]
  have hσq : σ^q = θ^(2-p.val)*σ^p.val := by
    calc
      σ^q = Real.exp (Real.log σ*q) := Real.rpow_def_of_pos hσ q
      _ = Real.exp (p.val*Real.log σ+(2-p.val)*Real.log θ) := by
        rw [mul_comm (Real.log σ) q, hqlog]
      _ = Real.exp ((2-p.val)*Real.log θ)*Real.exp (p.val*Real.log σ) := by
        have hsum : p.val*Real.log σ+(2-p.val)*Real.log θ =
            (2-p.val)*Real.log θ+p.val*Real.log σ := by ring
        rw [hsum, Real.exp_add]
      _ = θ^(2-p.val)*σ^p.val := by
        rw [show (2-p.val)*Real.log θ=Real.log θ*(2-p.val) by ring,
          ← Real.rpow_def_of_pos hθ.1,
          show p.val*Real.log σ=Real.log σ*p.val by ring,
          ← Real.rpow_def_of_pos hσ]
  have hθrpow : θ^(2-p.val) < 1 := Real.rpow_lt_one hθ.1.le hθ.2 hθexp
  have hσrpow : σ^p.val < σ := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt hσ hσlt p.one_lt
  have hdecay : θ^(2-p.val)*σ^p.val < 1/2 := by
    calc
      θ^(2-p.val)*σ^p.val < 1*σ^p.val :=
        mul_lt_mul_of_pos_right hθrpow (Real.rpow_pos_of_pos hσ _)
      _ < 1*(1/16) := mul_lt_mul_of_pos_left hσrpow zero_lt_one
      _ = 1/16 := by ring
      _ < 1/2 := by norm_num
  refine ⟨K, θ, σ, q, hK, hθ, hσ, h8σ, hdecay, rfl, hq, ?_⟩
  intro R0 ω0 top x hR0 hω0 R ω H B U hU hQ u G hhom hbound
  let z0 : PParabolic.Space n × ℝ := (x,0)
  let U0 : Set (PParabolic.Space n × ℝ) := (fun z => z0+z) ⁻¹' U
  let u0 : PParabolic.Space n × ℝ → ℝ := fun z => u (z0+z)
  let G0 : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => G (z0+z)
  have hhomPlus : PParabolic.IsWeakSupersolutionWith p U u G := by
    refine ⟨hhom.1, ?_⟩
    intro φ _hφ
    simpa only [(hhom.2 φ).2] using (le_rfl : 0 ≤ (0:ℝ))
  have hnegEnergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => -u z) (fun z => -G z) := by
    rcases hhom.1 with ⟨hu, hG, hlocal⟩
    refine ⟨hu.neg, hG.neg, ?_⟩
    intro D hD hDc a b hab hDU
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := (hlocal D hD hDc a b hab hDU)))
  have hhomNeg : PParabolic.IsWeakSupersolutionWith p U (fun z => -u z) (fun z => -G z) := by
    refine ⟨hnegEnergy, ?_⟩
    intro φ _hφ
    have hneg : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -u z) (fun z => -G z) φ =
        fun z => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z := by
      funext z
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.Evolution.pFlux_neg, inner_neg_left]
      ring
    rw [hneg, integral_neg, (hhom.2 φ).2]
    simp
  have hhom0 : PParabolic.IsWeakSupersolutionWith p U0 u0 G0 := by
    simpa only [U0, u0, G0] using (PParabolic.IsWeakSupersolutionWith.Internal.translate (hu := hhomPlus) z0)
  have hhomNeg0 : PParabolic.IsWeakSupersolutionWith p U0 (fun z => -u0 z) (fun z => -G0 z) := by
    simpa only [U0, u0, G0, Pi.neg_apply] using (PParabolic.IsWeakSupersolutionWith.Internal.translate (hu := hhomNeg) z0)
  have hmapTranslate (a : PParabolic.Space n × ℝ) (S : Set (PParabolic.Space n × ℝ)) :
      Measure.map (fun z : PParabolic.Space n × ℝ => a+z)
          (volume.restrict ((fun z => a+z) ⁻¹' S)) = volume.restrict S := by
    have hglobal0 := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict a.1 a.2
      zero_lt_one zero_lt_one univ univ
    simp only [preimage_univ, Measure.restrict_univ] at hglobal0
    have hfun : (fun z : PParabolic.Space n × ℝ => a+z) =
        PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime a.1 a.2 1 1 := by
      funext z
      cases z with
      | mk y t =>
        apply Prod.ext <;> simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
          PParabolic.Equation.LocalEnergy.Scaling.affineTime]
    have hglobal : Measure.map (fun z : PParabolic.Space n × ℝ => a+z) volume = volume := by
      rw [hfun]
      simpa only [one_pow, one_mul, inv_one, ENNReal.ofReal_one, one_smul,
        ← Measure.volume_eq_prod] using hglobal0
    have hm := (Homeomorph.addLeft a).toMeasurableEquiv.restrict_map volume S
    change (Measure.map (fun z : PParabolic.Space n × ℝ => a+z) volume).restrict S =
      Measure.map (fun z => a+z)
        (volume.restrict ((fun z => a+z) ⁻¹' S)) at hm
    rw [← hm, hglobal]
  have hmpU : MeasurePreserving (fun z : PParabolic.Space n × ℝ => z0+z)
      (volume.restrict U0) (volume.restrict U) := by
    refine ⟨by fun_prop, ?_⟩
    exact hmapTranslate z0 U
  have hbound0 : ∀ᵐ z ∂volume.restrict U0, |u0 z| ≤ ω0/2 := by
    simpa only [u0] using hmpU.quasiMeasurePreserving.ae hbound
  let hBallImage : ∀ r : ℝ,
      (fun y : PParabolic.Space n => x+y) '' PParabolic.euclideanBall (n := n) r = B r := by
    intro r
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      change PParabolic.spatialLength ((x+y)-x) < r
      rw [add_sub_cancel_left]
      exact hy
    · intro hy
      refine ⟨y-x, ?_, ?_⟩
      · change PParabolic.spatialLength (y-x) < r
        exact hy
      · simp
  have hBallClosureImage (r : ℝ) :
      (fun y : PParabolic.Space n => x+y) '' closure (PParabolic.euclideanBall (n := n) r) = closure (B r) := by
    calc
      (fun y : PParabolic.Space n => x+y) '' closure (PParabolic.euclideanBall (n := n) r) =
          closure ((fun y : PParabolic.Space n => x+y) '' PParabolic.euclideanBall (n := n) r) := by
        change (Homeomorph.addLeft x) '' closure (PParabolic.euclideanBall (n := n) r) =
          closure ((Homeomorph.addLeft x) '' PParabolic.euclideanBall (n := n) r)
        exact (Homeomorph.addLeft x).image_closure _
      _ = closure (B r) := by rw [hBallImage]
  have hQ0 : closure (PParabolic.euclideanBall (n := n) (8*R 0)) ×ˢ Icc (top-H 0) top ⊆ U0 := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    change (z0+(y,t)) ∈ U
    have hyx : (x+y) ∈ closure (B (8*R 0)) := by
      rw [← hBallClosureImage]
      exact ⟨y,hy,rfl⟩
    have hpair : (x+y,t) ∈ closure (B (8*R0)) ×ˢ Icc (top-H 0) top :=
      ⟨by simpa [R] using hyx, ht⟩
    have heq : z0+(y,t)=(x+y,t) := by
      apply Prod.ext <;> simp [z0]
    rw [heq]
    exact hQ hpair
  have hU0 : IsOpen U0 := by
    exact hU.preimage (Homeomorph.addLeft z0).continuous
  have hσnonneg : 0 ≤ σ := hσ.le
  have hθnonneg : 0 ≤ θ := hθ.1.le
  have hRpos (j : ℕ) : 0 < R j := mul_pos (pow_pos hσ j) hR0
  have hωpos (j : ℕ) : 0 < ω j := mul_pos (pow_pos hθ.1 j) hω0
  have hRsucc (j : ℕ) : R (j+1) = σ*R j := by
    dsimp [R]
    rw [pow_succ]
    ring
  have hωsucc (j : ℕ) : ω (j+1) = θ*ω j := by
    dsimp [ω]
    rw [pow_succ]
    ring
  have hHsucc (j : ℕ) : H (j+1) = H j*(θ^(2-p.val)*σ^p.val) := by
    calc
      H (j+1) = K*((θ*ω j)^(2-p.val))*((σ*R j)^p.val) := by
        simp only [H, hωsucc, hRsucc]
      _ = K*(θ^(2-p.val)*ω j^(2-p.val))*(σ^p.val*R j^p.val) := by
        rw [Real.mul_rpow hθnonneg (hωpos j).le,
          Real.mul_rpow hσnonneg (hRpos j).le]
      _ = H j*(θ^(2-p.val)*σ^p.val) := by
        simp only [H]
        ring
  have hHpos (j : ℕ) : 0 < H j := by
    dsimp [H]
    exact mul_pos (mul_pos hK (Real.rpow_pos_of_pos (hωpos j) _))
      (Real.rpow_pos_of_pos (hRpos j) _)
  have hHhalf (j : ℕ) : H (j+1) < H j/2 := by
    rw [hHsucc]
    calc
      H j*(θ^(2-p.val)*σ^p.val) < H j*(1/2) :=
        mul_lt_mul_of_pos_left hdecay (hHpos j)
      _ = H j/2 := by ring
  have hHle : ∀ j : ℕ, H j ≤ H 0 := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j hj =>
      have hs := hHhalf j
      have hn := (hHpos j).le
      linarith
  have hRle : ∀ j : ℕ, R j ≤ R 0 := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j hj =>
      rw [hRsucc]
      nlinarith [hRpos j, hσlt]
  have hQj (j : ℕ) :
      closure (PParabolic.euclideanBall (n := n) (8*R j)) ×ˢ Icc (top-H j) top ⊆ U0 := by
    have hball : PParabolic.euclideanBall (n := n) (8*R j) ⊆ PParabolic.euclideanBall (n := n) (8*R 0) := by
      intro y hy
      exact lt_of_lt_of_le hy (mul_le_mul_of_nonneg_left (hRle j) (by norm_num))
    have hballcl := closure_mono hball
    intro z hz
    apply hQ0
    refine ⟨hballcl hz.1, ?_⟩
    constructor <;> dsimp at * <;> linarith [hHle j, hz.2.1, hz.2.2]
  have hreceiver_subset (j : ℕ) :
      PParabolic.euclideanBall (n := n) (R j) ×ˢ Ioo (top-H j/2) top ⊇
        PParabolic.euclideanBall (n := n) (8*R (j+1)) ×ˢ Ioo (top-H (j+1)) top := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have hr : 8*R (j+1) < R j := by
        rw [hRsucc]
        nlinarith [hRpos j, h8σ]
      exact lt_trans hz.1 hr
    · constructor
      · have ht := hHhalf j
        dsimp at *
        linarith [hz.2.1]
      · exact hz.2.2
  have hQimage (j : ℕ) :
      (fun z : PParabolic.Space n × ℝ => z0+z) ''
          (PParabolic.euclideanBall (n := n) (8*R j) ×ˢ Ioo (top-H j) top) =
        B (8*R j) ×ˢ Ioo (top-H j) top := by
    ext y
    constructor
    · rintro ⟨z,⟨hz,ht⟩,rfl⟩
      dsimp only [z0]
      simp only [Prod.fst_add, Prod.snd_add, zero_add, Set.mem_prod]
      constructor
      · rw [← hBallImage]
        exact ⟨z.1,hz,rfl⟩
      · simpa only [Prod.snd_add, zero_add] using ht
    · rintro ⟨hy,ht⟩
      refine ⟨(y.1-x,y.2), ⟨?_, ?_⟩, ?_⟩
      · change PParabolic.spatialLength (y.1-x) < 8*R j
        exact hy
      · exact ht
      · apply Prod.ext <;> simp [z0]
  have translateAE {S0 Sx : Set (PParabolic.Space n × ℝ)}
      (himage : (fun z : PParabolic.Space n × ℝ => z0+z) '' S0 = Sx)
      (hS0 : MeasurableSet S0) {P : PParabolic.Space n × ℝ → Prop}
      (hsource : ∀ᵐ z ∂volume.restrict S0, P (z0+z)) :
      ∀ᵐ y ∂volume.restrict Sx, P y := by
    have hpre : (fun y : PParabolic.Space n × ℝ => -z0+y) ⁻¹' S0 = Sx := by
      ext y
      constructor
      · intro hy
        have heq : z0+(-z0+y)=y := by abel
        have hy' : y ∈ (fun z : PParabolic.Space n × ℝ => z0+z) '' S0 := by
          exact ⟨-z0+y,hy,heq⟩
        rw [himage] at hy'
        exact hy'
      · intro hy
        have hyimage : y ∈ (fun z : PParabolic.Space n × ℝ => z0+z) '' S0 := himage.symm ▸ hy
        rcases hyimage with ⟨z,hz,hzy⟩
        have hzy' : z0+z=y := by simpa using hzy
        have heq : -z0+y=z := by
          simpa only [hzy'] using (show -z0+(z0+z)=z by abel)
        change -z0+y ∈ S0
        simpa only [heq] using hz
    have hmp : MeasurePreserving (fun y : PParabolic.Space n × ℝ => -z0+y)
        (volume.restrict Sx) (volume.restrict S0) := by
      refine ⟨by fun_prop, ?_⟩
      have hm := hmapTranslate (-z0) S0
      rw [hpre] at hm
      exact hm
    have hae := hmp.quasiMeasurePreserving.ae hsource
    filter_upwards [hae] with y hy
    have heq : z0+(-z0+y)=y := by abel
    simpa only [heq] using hy
  let Q : ℕ → Set (PParabolic.Space n × ℝ) :=
    fun j => PParabolic.euclideanBall (n := n) (8*R j) ×ˢ Ioo (top-H j) top
  have hQ0open : Q 0 ⊆ U0 := by
    intro z hz
    apply hQ0
    exact ⟨subset_closure hz.1, ⟨hz.2.1.le,hz.2.2.le⟩⟩
  have hbase : ∀ᵐ z ∂volume.restrict (Q 0),
      -ω0/2 ≤ u0 z ∧ u0 z ≤ ω0/2 := by
    have h := ae_mono (Measure.restrict_mono hQ0open le_rfl) hbound0
    filter_upwards [h] with z hz
    simpa only [neg_div] using abs_le.mp hz
  let P : ℕ → Type := fun j =>
    {q : (ℝ×ℝ)×(ℝ×ℝ) //
      q.1.2-q.1.1=ω j ∧
      (∀ᵐ z ∂volume.restrict (Q j), q.1.1≤u0 z ∧ u0 z≤q.1.2) ∧
      q.2.1≤q.1.1 ∧ q.1.2≤q.2.2}
  have hstart : P 0 := by
    refine ⟨((-ω0/2,ω0/2),(-ω0/2,ω0/2)), ?_⟩
    refine ⟨?_,hbase,le_rfl,le_rfl⟩
    dsimp [ω]
    ring
  let hstep : ∀ j, P j → P (j+1) := by
    classical
    intro j s
    rcases s with ⟨⟨⟨curLo,curHi⟩,⟨prevLo,prevHi⟩⟩,
      ⟨hwidth,hbounds,hprevLo,hprevHi⟩⟩
    have hwidth' : curHi-curLo=ω j := by simpa using hwidth
    have hQj' : closure (PParabolic.euclideanBall (n := n) (8*R j)) ×ˢ Icc (top-H j) top ⊆ U0 := hQj j
    have hclock : top-H j+K*(ω j)^(2-p.val)*(R j)^p.val=top := by
      dsimp [H]
      ring
    have hQj'' : closure (PParabolic.euclideanBall (n := n) (8*R j)) ×ˢ
        Icc (top-H j) (top-H j+K*(ω j)^(2-p.val)*(R j)^p.val) ⊆ U0 := by
      simpa only [hclock] using hQj'
    have hboundsGain : ∀ᵐ z ∂volume.restrict
        (PParabolic.euclideanBall (n := n) (8*R j) ×ˢ
          Ioo (top-H j) (top-H j+K*(ω j)^(2-p.val)*(R j)^p.val)),
        curLo ≤ u0 z ∧ u0 z ≤ curHi := by
      simpa only [Q,hclock] using hbounds
    let hstepdata := hGain (R j) (ω j) (top-H j) curLo curHi
      (hRpos j) (hωpos j) hwidth U0 hU0 hQj'' u0 G0 hhom0 hhomNeg0 hboundsGain
    let sseq : ℕ → ℝ := Classical.choose hstepdata
    have hstepdata' := Classical.choose_spec hstepdata
    let rseq : ℕ → ℝ := Classical.choose hstepdata'
    have hstepSpec := Classical.choose_spec hstepdata'
    have hside := hstepSpec.2.2.2.2.2
    have hnewwidth (lo hi : ℝ)
        (hlo : lo = curLo+ε*ω j) (hhi : hi=curHi) : hi-lo=ω (j+1) := by
      rw [hlo,hhi,hωsucc j]
      dsimp [θ]
      linarith [hwidth']
    have hnewwidth' (lo hi : ℝ)
        (hlo : lo=curLo) (hhi : hi=curHi-ε*ω j) : hi-lo=ω (j+1) := by
      rw [hlo,hhi,hωsucc j]
      dsimp [θ]
      linarith [hwidth']
    have hsub := hreceiver_subset j
    let LowSide : Prop := ∀ᵐ z ∂volume.restrict
        (PParabolic.euclideanBall (n := n) (R j) ×ˢ Ioo (top-H j/2) top),
        curLo+ε*ω j ≤ u0 z ∧ u0 z ≤ curHi
    let HighSide : Prop := ∀ᵐ z ∂volume.restrict
        (PParabolic.euclideanBall (n := n) (R j) ×ˢ Ioo (top-H j/2) top),
        curLo ≤ u0 z ∧ u0 z ≤ curHi-ε*ω j
    have hclockHalf : top-H j+K*(ω j)^(2-p.val)*(R j)^p.val/2=top-H j/2 := by
      dsimp [H]
      ring
    have hside' : LowSide ∨ HighSide := by
      rcases hside with ⟨_,hlow⟩ | ⟨_,hhigh⟩
      · left
        simpa only [LowSide,hclock,hclockHalf] using hlow
      · right
        simpa only [HighSide,hclock,hclockHalf] using hhigh
    by_cases hlow : LowSide
    · let lo := curLo+ε*ω j
      let hi := curHi
      have hbounds' : ∀ᵐ z ∂volume.restrict (Q (j+1)), lo≤u0 z ∧ u0 z≤hi := by
        have h := ae_mono (Measure.restrict_mono hsub le_rfl) hlow
        filter_upwards [h] with z hz
        simpa only [Q,lo,hi] using hz
      refine ⟨((lo,hi),(curLo,curHi)), ?_⟩
      refine ⟨hnewwidth lo hi rfl rfl,hbounds',?_,?_⟩
      · dsimp [lo]
        exact le_add_of_nonneg_right (mul_nonneg (le_of_lt hε.1) (hωpos j).le)
      · rfl
    · have hhigh : HighSide := by
        rcases hside' with hleft|hright
        · exact False.elim (hlow hleft)
        · exact hright
      let lo := curLo
      let hi := curHi-ε*ω j
      have hbounds' : ∀ᵐ z ∂volume.restrict (Q (j+1)), lo≤u0 z ∧ u0 z≤hi := by
        have h := ae_mono (Measure.restrict_mono hsub le_rfl) hhigh
        filter_upwards [h] with z hz
        simpa only [Q,lo,hi] using hz
      refine ⟨((lo,hi),(curLo,curHi)), ?_⟩
      refine ⟨hnewwidth' lo hi rfl rfl,hbounds',?_,?_⟩
      · rfl
      · dsimp [hi]
        exact sub_le_self _ (mul_nonneg (le_of_lt hε.1) (hωpos j).le)
  let S : ∀ j, P j := Nat.rec hstart hstep
  let l : ℕ → ℝ := fun j => (S j).val.1.1
  let h : ℕ → ℝ := fun j => (S j).val.1.2
  have hinterval (j : ℕ) : h j-l j=ω j := (S j).property.1
  have horder (j : ℕ) : l j≤l (j+1) ∧ h (j+1)≤h j := by
    have hrel := (S (j+1)).property.2.2
    have heq : (S (j+1)).val.2=(S j).val.1 := by
      cases hs : S j with
      | mk val property =>
        rw [show j+1=Nat.succ j by omega]
        dsimp only [S]
        have hs' : Nat.rec hstart hstep j = (⟨val,property⟩ : P j) := by
          simpa only [S] using hs
        rw [hs']
        rcases property with ⟨hwidth,hbounds,hprevLo,hprevHi⟩
        simp [hstep]
        split_ifs <;> rfl
    simpa only [l,h,heq] using hrel
  have hbounds (j : ℕ) :
      ∀ᵐ y ∂volume.restrict (B (8*R j) ×ˢ Ioo (top-H j) top),
        l j≤u y ∧ u y≤h j := by
    apply translateAE (hQimage j)
      ((PParabolic.Analysis.isOpen_euclideanBall (n := n) (8*R j)).prod isOpen_Ioo).measurableSet
    exact (S j).property.2.1
  have hnested (j : ℕ) :
      B (8*R (j+1)) ×ˢ Ioo (top-H (j+1)) top ⊆
        B (R j) ×ˢ Ioo (top-H j/2) top := by
    intro z hz
    refine ⟨?_,?_⟩
    · have hr : 8*R (j+1)<R j := by
        rw [hRsucc]
        nlinarith [hRpos j,h8σ]
      exact lt_trans hz.1 hr
    · constructor
      · have hh := hHhalf j
        dsimp at *
        linarith [hz.2.1]
      · exact hz.2.2
  have hpowθ (j : ℕ) : (θ^j)^(2-p.val)=(θ^(2-p.val))^j := by
    rw [← Real.rpow_natCast_mul hθnonneg j (2-p.val),
      show (j:ℝ)*(2-p.val)=(2-p.val)*(j:ℝ) by ring,
      Real.rpow_mul_natCast hθnonneg]
  have hpowσ (j : ℕ) : (σ^j)^p.val=(σ^p.val)^j := by
    rw [← Real.rpow_natCast_mul hσnonneg j p.val,
      show (j:ℝ)*p.val=p.val*(j:ℝ) by ring,
      Real.rpow_mul_natCast hσnonneg]
  let hA := θ^(2-p.val)*σ^p.val
  have hA_pow (j : ℕ) : hA^j=σ^((j:ℝ)*q) := by
    calc
      hA^j=(σ^q)^j := by simp [hA, hσq]
      _ = σ^(q*(j:ℝ)) := by rw [← Real.rpow_mul_natCast hσnonneg q j]
      _ = σ^((j:ℝ)*q) := by congr 1; ring
  have hHexpand (j : ℕ) : H j=K*ω0^(2-p.val)*R0^p.val*hA^j := by
    dsimp [H,ω,R]
    rw [Real.mul_rpow (pow_nonneg hθnonneg j) hω0.le,
      Real.mul_rpow (pow_nonneg hσnonneg j) hR0.le,
      hpowθ j,hpowσ j]
    calc
      K*((θ^(2-p.val))^j*ω0^(2-p.val))*((σ^p.val)^j*R0^p.val) =
          K*ω0^(2-p.val)*R0^p.val*((θ^(2-p.val))^j*(σ^p.val)^j) := by ring
      _ = K*ω0^(2-p.val)*R0^p.val*(θ^(2-p.val)*σ^p.val)^j := by rw [← mul_pow]
      _ = K*ω0^(2-p.val)*R0^p.val*hA^j := by rfl
  have hheight (j : ℕ) : H j=K*ω0^(2-p.val)*R0^p.val*σ^((j:ℝ)*q) := by
    rw [hHexpand,hA_pow]
  refine ⟨l,h,hinterval,horder,hbounds,hnested,hheight⟩

end Wiener.LocalEnergy.Weak
