/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStepComposition
public import PParabolic.Regularity.Degenerate.InitialTraceQuarterExpansion
public import PParabolic.Regularity.Degenerate.PersistenceRightTrace
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Hot
end Wiener.LocalEnergy.Hot

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Hot

/-- The predicate that a bounded nonnegative weak supersolution has local
source-energy paths and continuous L² slices on compactly contained balls. The
domain is the open ball and open time interval. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.HasBoundedEnergyOnTraceBall {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (y : PParabolic.Space n) (R s S : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y R ×ˢ Ioo s S) u G ∧
  (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y R ×ˢ Ioo s S), 0 ≤ u z) ∧
  MemLp u ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y R ×ˢ Ioo s S)) ∧
  PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
    (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y R) s S u G ∧
  ∀ r : ℝ, 0 < r → r < R → ∀ t ∈ Ico s S,
    MemLp (fun x => u (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r)) ∧
    Tendsto (fun τ : ℝ => eLpNorm (fun x => u (x,τ)-u (x,t)) 2
      (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r))) (𝓝[Ico s S] t) (𝓝 0)

private theorem HasBoundedEnergyOnTraceBall.lower_bound_every_slice
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {hp : 2 < p.val}
    {y : PParabolic.Space n} {R s S : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.Internal.LocalEnergy.Hot.HasBoundedEnergyOnTraceBall hn p hp y R s S u G)
    {ρ A B k : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hwindow : Ioo A B ⊆ Ico s S)
    (horder : ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ ×ˢ Ioo A B), k ≤ u z) :
    ∀ t ∈ Ioo A B, ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ), k ≤ u (x,t) := by
  let μ : Measure (PParabolic.Space n) := volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ)
  have hb : Bornology.IsBounded (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ) := by
    change Bornology.IsBounded (PParabolic.FunctionSpaces.quantitativePhysicalBall y ρ)
    exact PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y ρ
  have hfinite : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hprod : ∀ᵐ z ∂μ.prod (volume.restrict (Ioo A B)), k ≤ u z := by
    simpa only [μ, Measure.prod_restrict, ← Measure.volume_eq_prod] using horder
  have hsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hprod
  exact @PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_open_slice_lower_bound (PParabolic.Space n) inferInstance μ hfinite A B k u
    (fun t ht => (hu.2.2.2.2 ρ hρ hρR t (hwindow ht)).1)
    (fun t ht => ((hu.2.2.2.2 ρ hρ hρR t (hwindow ht)).2).mono_left
      (nhdsWithin_mono _ hwindow)) hsections

/-- Uniform charging ratio and the whole two-step construction.
The one-step constants are existential outputs, before all solution data. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_uniform_local_expansion (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (α : ℝ) (hα : α ∈ Ioo 0 1) :
    ∃ Tα μα Tf μf a D A B γ : ℝ,
      0 < Tα ∧ 0 < μα ∧ μα ≤ 1 ∧ 0 < Tf ∧ 0 < μf ∧ μf ≤ 1 ∧
      a = min (min (μα/2) (1/2))
        ((Tf*(3/2:ℝ)^p.val/(3*Tα+4))^(1/(p.val-2))) ∧
      0 < a ∧ D = Tf*a^(2-p.val)*(3/2:ℝ)^p.val ∧ 3*Tα+4 ≤ D ∧
      A = 3*Tα/4+D/2 ∧ B = 3*Tα/4+D ∧ γ = μf*a/2 ∧
      0 < A ∧ A < B ∧ 0 < γ ∧
      B ≤ 5*D/4 ∧ 4 ≤ D ∧ B-A = D/2 ∧
      (1/7:ℝ) ≤ (B-A)/(2*B+4) ∧ (1/16:ℝ) ≤ (B-A)/(2*B+4) ∧
      ∀ (y : PParabolic.Space n) (r N s : ℝ), 0 < r → 0 < N →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.Internal.LocalEnergy.Hot.HasBoundedEnergyOnTraceBall hn p hp y (6*r) s
        (s+B*N^(2-p.val)*r^p.val) u G →
      ENNReal.ofReal α*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r) ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r | N < u (x,s)} →
      let t := s+(3/4:ℝ)*Tα*N^(2-p.val)*r^p.val
      (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*r)),
        μα*N ≤ u (x,t) ∧ 2*a*N ≤ u (x,t)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (3*r) ×ˢ
        Ioo (s+A*N^(2-p.val)*r^p.val) (s+B*N^(2-p.val)*r^p.val)), γ*N < u z) := by
  obtain ⟨Tα0, μα0, hTα0, hμα0, hfirst⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_initial_trace_quarter_expansion hn p hp α hα
  have hαf : (1/2 : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨Tf, μf0, hTf, hμf0, hsecond⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_initial_trace_quarter_expansion hn p hp (1/2 : ℝ) hαf
  let Tα := Tα0
  let μα := min μα0 1
  let μf := min μf0 1
  have hTα : 0 < Tα := by exact lt_of_lt_of_le (by norm_num) hTα0
  have hμα : 0 < μα := lt_min hμα0 (by norm_num)
  have hμαle : μα ≤ 1 := min_le_right _ _
  have hμf : 0 < μf := lt_min hμf0 (by norm_num)
  have hμfle : μf ≤ 1 := min_le_right _ _
  have hpminus : 0 < p.val-2 := by linarith
  let root := (Tf*(3/2:ℝ)^p.val/(3*Tα+4))^(1/(p.val-2))
  let a := min (min (μα/2) (1/2)) root
  have hrootBase : 0 < Tf*(3/2:ℝ)^p.val/(3*Tα+4) := by positivity
  have hroot : 0 < root := Real.rpow_pos_of_pos hrootBase _
  have ha : 0 < a := by dsimp [a]; positivity
  have haμ : a ≤ μα/2 := by
    dsimp [a]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have haHalf : a ≤ 1/2 := by
    dsimp [a]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have haRoot : a ≤ root := by dsimp [a]; exact min_le_right _ _
  let D := Tf*a^(2-p.val)*(3/2:ℝ)^p.val
  have hDbase : 0 < Tf*(3/2:ℝ)^p.val := by positivity
  have hDlower : 3*Tα+4 ≤ D := by
    have hexp : 2-p.val ≤ 0 := by linarith
    have hrootpow : root^(2-p.val) ≤ a^(2-p.val) :=
      Real.rpow_le_rpow_of_nonpos ha haRoot hexp
    have hrootpow' : root^(2-p.val) =
        (Tf*(3/2:ℝ)^p.val/(3*Tα+4))⁻¹ := by
      dsimp [root]
      rw [← Real.rpow_mul (le_of_lt hrootBase)]
      have hexponent : (1/(p.val-2))*(2-p.val) = -1 := by
        field_simp
        ; ring
      rw [hexponent, Real.rpow_neg_one]
    have hcancel : (Tf*(3/2:ℝ)^p.val) *
        (Tf*(3/2:ℝ)^p.val/(3*Tα+4))⁻¹ = 3*Tα+4 := by
      field_simp
    calc
      3*Tα+4 = (Tf*(3/2:ℝ)^p.val) * root^(2-p.val) := by rw [hrootpow', hcancel]
      _ ≤ (Tf*(3/2:ℝ)^p.val) * a^(2-p.val) :=
        mul_le_mul_of_nonneg_left hrootpow (le_of_lt hDbase)
      _ = D := by dsimp [D]; ring
  let A := 3*Tα/4+D/2
  let B := 3*Tα/4+D
  let γ := μf*a/2
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hBupper : B ≤ 5*D/4 := by
    have h3T : 3*Tα ≤ D := by linarith
    dsimp [B]
    linarith
  have hDfour : 4 ≤ D := by linarith
  have hBA : B-A = D/2 := by dsimp [A, B]; ring
  have hden : 0 < 2*B+4 := by dsimp [B]; positivity
  have hratio7 : (1/7:ℝ) ≤ (B-A)/(2*B+4) := by
    rw [le_div_iff₀ hden, hBA]
    have hB' : B ≤ 5*D/4 := hBupper
    linarith
  refine ⟨Tα, μα, Tf, μf, a, D, A, B, γ,
    hTα, hμα, hμαle, (by linarith : 0 < Tf), hμf, hμfle, rfl, ha, rfl,
    hDlower, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hBA, hratio7, ?_, ?_⟩
  · dsimp [A]; positivity
  · dsimp [A, B]
    linarith [hDpos]
  · dsimp [γ]; positivity
  · exact hBupper
  · exact hDfour
  · exact le_trans (by norm_num : (1/16:ℝ) ≤ 1/7) hratio7
  · intro y r N s hr hN u G hdata hseed
    dsimp only
    let q : ℝ := N^(2-p.val)*r^p.val
    have hq : 0 < q := by dsimp [q]; positivity
    have hTαleB : Tα ≤ B := by dsimp [B]; linarith
    have hBpos : 0 < B := by dsimp [B]; positivity
    have hT1pos : 0 < Tα*N^(2-p.val)*r^p.val := by positivity
    have hT1le : Tα*N^(2-p.val)*r^p.val ≤ B*N^(2-p.val)*r^p.val := by
      calc
        Tα*N^(2-p.val)*r^p.val = Tα*q := by dsimp [q]; ring
        _ ≤ B*q := mul_le_mul_of_nonneg_right hTαleB hq.le
        _ = B*N^(2-p.val)*r^p.val := by dsimp [q]; ring
    let U : Set (PParabolic.Space n × ℝ) :=
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (6*r) ×ˢ Ioo s (s+B*N^(2-p.val)*r^p.val)
    have hballOpen : IsOpen (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (6*r)) := by
      change IsOpen (PParabolic.FunctionSpaces.quantitativePhysicalBall y (6*r))
      exact PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (6*r)
    have hUopen : IsOpen U := by
      simpa only [U] using hballOpen.prod isOpen_Ioo
    have hweak : PParabolic.IsWeakSupersolutionWith p U u G := by
      simpa only [U] using hdata.1
    have hnon : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z := by
      simpa only [U] using hdata.2.1
    have hbounded : MemLp u ∞ (volume.restrict U) := by
      simpa only [U] using hdata.2.2.1
    have hpaths := hdata.2.2.2.1
    have htrace := hdata.2.2.2.2
    have hfirstEndLe : s+Tα*N^(2-p.val)*r^p.val ≤ s+B*N^(2-p.val)*r^p.val :=
      add_le_add_right hT1le s
    have hfirstContain :
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (4*r) ×ˢ Ioo s (s+Tα*N^(2-p.val)*r^p.val) ⊆ U := by
      intro z hz
      change z.1 ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (6*r) ∧
        z.2 ∈ Ioo s (s+B*N^(2-p.val)*r^p.val)
      refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono y (by nlinarith only [hr]) hz.1, ?_⟩
      exact ⟨hz.2.1, lt_of_lt_of_le hz.2.2 hfirstEndLe⟩
    have hpathsFirst : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (4*r)) s
        (s+Tα*N^(2-p.val)*r^p.val) u G := by
      intro D hD hb hDc hDsub a c hsa hac hc
      have hDsub6 : closure D ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (6*r) :=
        hDsub.trans (PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono y (by nlinarith only [hr]))
      exact hpaths D hD hb hDc hDsub6 a c hsa hac
        (lt_of_lt_of_le hc hfirstEndLe)
    let u0 : PParabolic.Space n → ℝ := fun x => u (x,s)
    have htraceFirst : ∀ ρ : ℝ, 0 < ρ → ρ < 4*r →
        MemLp u0 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ)) ∧
        Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ)))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s (s+Tα*N^(2-p.val)*r^p.val)) (𝓝 0) := by
      intro ρ hρ hρ4
      have hρ6 : ρ < 6*r := by nlinarith only [hρ4, hr]
      have hsIco : s ∈ Ico s (s+B*N^(2-p.val)*r^p.val) := by
        refine ⟨le_rfl, ?_⟩
        have hpos : 0 < B*N^(2-p.val)*r^p.val := by positivity
        linarith
      have htraceAt := htrace ρ hρ hρ6 s hsIco
      have hwindow : Ioo s (s+Tα*N^(2-p.val)*r^p.val) ⊆
          Ico s (s+B*N^(2-p.val)*r^p.val) := by
        intro t ht
        exact ⟨ht.1.le, lt_of_lt_of_le ht.2 hfirstEndLe⟩
      have hfilter : PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s (s+Tα*N^(2-p.val)*r^p.val) ≤
          𝓝[Ico s (s+B*N^(2-p.val)*r^p.val)] s :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s
          (s+Tα*N^(2-p.val)*r^p.val)).trans (nhdsWithin_mono _ hwindow)
      refine ⟨?_, ?_⟩
      · simpa only [u0] using htraceAt.1
      · have htraceAt' : Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ)))
            (𝓝[Ico s (s+B*N^(2-p.val)*r^p.val)] s) (𝓝 0) := by
          simpa only [u0] using htraceAt.2
        exact htraceAt'.mono_left hfilter
    have hfirstRaw := hfirst N r s y hN hr U hUopen hfirstContain u G u0
      hweak hnon hbounded hpathsFirst htraceFirst hseed
    have hfirstCap : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*r) ×ˢ Ioo (s+(Tα*N^(2-p.val)*r^p.val)/4)
          (s+Tα*N^(2-p.val)*r^p.val)), μα*N ≤ u z := by
      have hcap : μα*N ≤ μα0*N := mul_le_mul_of_nonneg_right
        (min_le_left μα0 1) hN.le
      filter_upwards [hfirstRaw] with z hz
      exact hcap.trans hz
    have hB2pos : 0 < 2*r := by positivity
    have hB2R : 2*r < 6*r := by nlinarith only [hr]
    have hfirstWindow : Ioo (s+(Tα*N^(2-p.val)*r^p.val)/4)
        (s+Tα*N^(2-p.val)*r^p.val) ⊆ Ico s
          (s+B*N^(2-p.val)*r^p.val) := by
      intro t ht
      have hstart : s < s+(Tα*N^(2-p.val)*r^p.val)/4 := by
        nlinarith only [hT1pos]
      exact ⟨(lt_trans hstart ht.1).le, lt_of_lt_of_le ht.2 hfirstEndLe⟩
    have hfirstSlices := (Wiener.LocalEnergy.Hot.HasBoundedEnergyOnTraceBall.lower_bound_every_slice (hu := hdata) hB2pos hB2R
      hfirstWindow hfirstCap)
    let t1 : ℝ := s+(3/4:ℝ)*Tα*N^(2-p.val)*r^p.val
    have ht1first : t1 ∈ Ioo (s+(Tα*N^(2-p.val)*r^p.val)/4)
        (s+Tα*N^(2-p.val)*r^p.val) := by
      dsimp [t1]
      constructor <;> nlinarith only [hT1pos]
    have hfirstSlice := hfirstSlices t1 ht1first
    have h2a : 2*a ≤ μα := by nlinarith only [haμ]
    have h2aN : 2*a*N ≤ μα*N := mul_le_mul_of_nonneg_right h2a hN.le
    have hr'pos : 0 < (3/2:ℝ)*r := mul_pos (by norm_num) hr
    let r' : ℝ := (3/2:ℝ)*r
    have h4r' : 4*r' = 6*r := by dsimp [r']; ring
    have h2r' : 2*r' = 3*r := by dsimp [r']; ring
    have haN : 0 < a*N := mul_pos ha hN
    have hlevel : a*N < 2*a*N := by nlinarith only [haN]
    have hB2open : IsOpen (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*r)) := by
      change IsOpen (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r))
      exact PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (2*r)
    have hfirstSlice2 : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*r)),
        2*a*N ≤ u (x,t1) := by
      filter_upwards [hfirstSlice] with x hx
      exact h2aN.trans hx
    have hfirstAE : ∀ᵐ x ∂volume, x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*r) →
        2*a*N ≤ u (x,t1) :=
      (ae_restrict_iff' hB2open.measurableSet).mp hfirstSlice2
    have hsmallB2 : PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r' ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*r) :=
      PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono y (by dsimp [r']; nlinarith only [hr])
    have hseed2 : ENNReal.ofReal (1/2:ℝ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r') ≤
        volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r' | a*N < u (x,t1)} := by
      have hmono : (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r' : Set (PParabolic.Space n)) ≤ᵐ[volume]
          {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r' | a*N < u (x,t1)} := by
        filter_upwards [hfirstAE] with x hx
        intro hxr
        exact ⟨hxr, hlevel.trans_le (hx (hsmallB2 hxr))⟩
      have hfull : volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r') ≤
          volume {x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r' | a*N < u (x,t1)} := measure_mono_ae hmono
      have hhalf : ENNReal.ofReal (1/2:ℝ)*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r') ≤
          volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r') := by
        calc
          _ ≤ 1*volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y r') :=
            mul_le_mul_of_nonneg_right (by norm_num) bot_le
          _ = _ := one_mul _
      exact hhalf.trans hfull
    let τ2 : ℝ := Tf*(a*N)^(2-p.val)*r'^p.val
    have hτ2scale : τ2 = D*q := by
      dsimp only [τ2, r', D, q]
      rw [Real.mul_rpow ha.le hN.le,
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ (3/2:ℝ)) hr.le]
      ring
    have hτ2pos : 0 < τ2 := by dsimp [τ2, r']; positivity
    have ht1pos : s < t1 := by
      dsimp [t1]
      nlinarith only [hT1pos]
    have hT2eq : t1+τ2 = s+B*N^(2-p.val)*r^p.val := by
      rw [hτ2scale]
      dsimp [t1, D, q, B]
      ring
    have ht1Ico : t1 ∈ Ico s (s+B*N^(2-p.val)*r^p.val) := by
      exact ⟨ht1pos.le, by simpa only [hT2eq] using lt_add_of_pos_right t1 hτ2pos⟩
    have hpathsSecond : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
        (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (4*r')) t1
        (t1+τ2) u G := by
      intro D' hD' hb' hD'c hD'sub a' c' hta' ha' hc'
      have hD'sub6 : closure D' ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (6*r) := by
        rw [h4r'] at hD'sub
        exact hD'sub
      have hsa' : s < a' := lt_trans ht1pos hta'
      have hcS : c' < s+B*N^(2-p.val)*r^p.val := by
        simpa only [hT2eq] using hc'
      exact hpaths D' hD' hb' hD'c hD'sub6 a' c' hsa' ha' hcS
    have htraceSecond : ∀ ρ : ℝ, 0 < ρ → ρ < 4*r' →
        MemLp (fun x => u (x,t1)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ)) ∧
        Tendsto (fun t => eLpNorm (fun x => u (x,t)-u (x,t1)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y ρ)))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t1 (t1+τ2)) (𝓝 0) := by
      intro ρ hρ hρr
      have hρ6 : ρ < 6*r := by rw [← h4r']; exact hρr
      have htraceAt := htrace ρ hρ hρ6 t1 ht1Ico
      have hwindow : Ioo t1 (t1+τ2) ⊆ Ico s
          (s+B*N^(2-p.val)*r^p.val) := by
        intro t ht
        exact ⟨(lt_trans ht1pos ht.1).le,
          by simpa only [hT2eq] using ht.2⟩
      have hfilter : PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t1 (t1+τ2) ≤
          𝓝[Ico s (s+B*N^(2-p.val)*r^p.val)] t1 :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin t1 (t1+τ2)).trans
          (nhdsWithin_mono _ hwindow)
      exact ⟨htraceAt.1, htraceAt.2.mono_left hfilter⟩
    have hsecondContain : PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (4*r') ×ˢ Ioo t1 (t1+τ2) ⊆ U := by
      intro z hz
      change z.1 ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (6*r) ∧
        z.2 ∈ Ioo s (s+B*N^(2-p.val)*r^p.val)
      refine ⟨by simpa only [h4r'] using hz.1, ?_⟩
      exact ⟨ht1pos.trans hz.2.1, by simpa only [hT2eq] using hz.2.2⟩
    have hsecondRaw := hsecond (a*N) r' t1 y haN hr'pos U hUopen hsecondContain
      u G (fun x => u (x,t1)) hweak hnon hbounded hpathsSecond htraceSecond hseed2
    have hsecondCap : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*r') ×ˢ Ioo (t1+τ2/4) (t1+τ2)),
        γ*N < u z := by
      have hcap : γ*N < μf*(a*N) := by
        dsimp [γ]
        nlinarith only [haN, hμf]
      have hcap' : μf*(a*N) ≤ μf0*(a*N) :=
        mul_le_mul_of_nonneg_right (min_le_left μf0 1) haN.le
      filter_upwards [hsecondRaw] with z hz
      exact (lt_of_lt_of_le (hcap.trans_le hcap') hz)
    have htargetStart : t1+τ2/4 ≤ s+A*N^(2-p.val)*r^p.val := by
      rw [hτ2scale]
      dsimp [t1, A, D, q]
      have hDq : 0 < D*(N^(2-p.val)*r^p.val) := mul_pos hDpos hq
      nlinarith only [hDq]
    have htargetInterval : Ioo (s+A*N^(2-p.val)*r^p.val)
        (s+B*N^(2-p.val)*r^p.val) ⊆ Ioo (t1+τ2/4) (t1+τ2) := by
      intro t ht
      exact ⟨lt_of_le_of_lt htargetStart ht.1,
        by simpa only [hT2eq] using ht.2⟩
    have h3ball : PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*r') = PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (3*r) := by
      rw [h2r']
    have hfinal : ∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (3*r) ×ˢ Ioo (s+A*N^(2-p.val)*r^p.val)
          (s+B*N^(2-p.val)*r^p.val)), γ*N < u z := by
      have hrestrict : PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (3*r) ×ˢ
          Ioo (s+A*N^(2-p.val)*r^p.val) (s+B*N^(2-p.val)*r^p.val) ⊆
          PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*r') ×ˢ Ioo (t1+τ2/4) (t1+τ2) := by
        intro z hz
        exact ⟨by simpa only [h3ball] using hz.1, htargetInterval hz.2⟩
      have hsecondStrict : ∀ᵐ z ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*r') ×ˢ Ioo (t1+τ2/4) (t1+τ2)), γ*N < u z := hsecondCap
      exact hsecondStrict.filter_mono
        (ae_mono (Measure.restrict_mono hrestrict le_rfl))
    have hfirstPair : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall y (2*r)),
        μα*N ≤ u (x,t1) ∧ 2*a*N ≤ u (x,t1) := by
      filter_upwards [hfirstSlice] with x hx
      exact ⟨hx, h2aN.trans hx⟩
    exact ⟨hfirstPair, hfinal⟩


end Wiener.LocalEnergy.Hot
