/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.TopIteration
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.IndexChoice
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.EssSup
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
open Classical

/-- A common choice of index and radius works conditionally for each boundary order. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_conditional_boundary_limits_from_local {n : ℕ} (p : PParabolic.Exponent) (ι : Type*)
    (Q : Set (PParabolic.Space n × ℝ)) (hQopen : IsOpen Q)
    (x : PParabolic.Space n) (t₀ R rstar : ℝ) (hR : 0 < R)
    (D : Set (PParabolic.Space n)) (k M : ℝ) (hM : 0 ≤ M)
    (sign : Fin n → ℝ) (hsign : ∀ i, sign i = -1 ∨ sign i = 1)
    (horth : ∀ y : PParabolic.Space n,
      (∀ i, 0 < sign i*(y i-x i) ∧ sign i*(y i-x i) < rstar) → y ∉ D)
    (eta delta epsilon b c lambda sigma rho₀ : ℝ)
    (heta : 0 < eta) (heta1 : eta < 1) (hsigma : 0 < sigma)
    (hsigma8 : sigma ≤ 1/8) (hlambda0 : 0 < lambda) (hcpos : 0 < c)
    (hrho₀ : 0 < rho₀) (hrstar : 16*rho₀ < rstar)
    (hcond : 2*(1-eta)^(2-p.val)*sigma^p.val ≤ 1-lambda)
    (hc : c = if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta)
    (hlambda : lambda = if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon)
    (hTau : ∀ τ : ℝ, t₀-R/4 < τ → τ < t₀+R/4 →
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ
        Ioo (τ-2*(c*(2*M+|k|+1)^(2-p.val)*rho₀^p.val)) τ) ⊆ Q)
    (hTend : Tendsto (fun j : ℕ =>
      c*(((1-eta)^j*(2*M+|k|+1))^(2-p.val))*((sigma^j*rho₀)^p.val))
      atTop (𝓝 0))
    (hPOS : (∀ (y : PParabolic.Space n) (s M rho : ℝ), 0 < M → 0 < rho →
        ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
        ∀ (u : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution p U u →
          let T : ℝ := if 2 < p.val then
              b^(p.val-2)*(eta*M)^(2-p.val)*delta*rho^p.val
            else if p.val = 2 then delta*rho^(2:ℝ)
            else delta*M^(2-p.val)*rho^p.val
          let lambda : ℝ := if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon
          (∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Ioo s (s+T)),
            0 ≤ u z) →
          closure {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*rho} ×ˢ Icc s (s+T) ⊆ U →
          Integrable (fun x : PParabolic.Space n => u (x,s))
            (volume.restrict {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}) →
          (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
            ∀ h : ℝ, 0 < h → h < d →
              (∫ t in Ioo s (s+h),
                ∫ x in {x : PParabolic.Space n | ∀ i, |x i-y i| < rho},
                  |u (x,t)-u (x,s)|) < e*h) →
          volume.real
              ({x : PParabolic.Space n | ∀ i, |x i-y i| < rho} ∩ {x | M ≤ u (x,s)}) ≥
            (1/2:ℝ)^(n+1) *
              (volume {x : PParabolic.Space n | ∀ i, |x i-y i| < rho}).toReal →
          ∀ᵐ z ∂volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i-y i| < 2*rho} ×ˢ
              Ioo (s+lambda*T) (s+T)),
            eta*M ≤ u z))

    (u : ι → PParabolic.Space n × ℝ → ℝ) (Pup Pdown : Prop)
    (hUp : Pup → (∀ i, PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k)) ∧ (∀ i, (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
      ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
        Metric.closedBall x' r' ×ˢ Icc a' b' ⊆ Q' →
        ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Ioo a' b'),
          Tendsto (fun h : ℝ => (2*h)⁻¹ * ∫ t in Ioo (s'-h) (s'+h),
            ∫ x : PParabolic.Space n in Metric.closedBall x' r',
              |v' (x,t)-v' (x,s')|) (nhdsWithin 0 (Ioi 0)) (𝓝 0))
      Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k)) ∧ (∀ i, ∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
      (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z)) ∧ (∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ M+|k|))
    (hDown : Pdown → (∀ i, PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (fun z => -u i z) (-k))) ∧ (∀ i, (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
      ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
        Metric.closedBall x' r' ×ˢ Icc a' b' ⊆ Q' →
        ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Ioo a' b'),
          Tendsto (fun h : ℝ => (2*h)⁻¹ * ∫ t in Ioo (s'-h) (s'+h),
            ∫ x : PParabolic.Space n in Metric.closedBall x' r',
              |v' (x,t)-v' (x,s')|) (nhdsWithin 0 (Ioi 0)) (𝓝 0))
      Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (fun z => -u i z) (-k))) ∧ (∀ i, ∀ H : ℝ, PParabolic.IsWeakSupersolution p Q
      (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (fun z => -u i z) (-k) z)) ∧ (∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (fun z => -u i z) (-k) z ≤ M+|k|)) :
    let H₀ : ℝ := 2*M+|k|+1
    let Tj : ℕ → ℝ := fun j => c*((((1-eta)^j)*H₀)^(2-p.val))*((sigma^j*rho₀)^p.val)
    (∀ τ : ℝ, t₀-R/4 < τ → τ < t₀+R/4 →
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ Ioo (τ-2*(c*H₀^(2-p.val)*rho₀^p.val)) τ) ⊆ Q) ∧
    Tendsto Tj atTop (𝓝 0) ∧
    (∀ τ : ℝ, t₀-R/4 < τ → τ < t₀+R/4 →
      (Pup → ∀ i : ι, ∀ j : ℕ,
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ (1-eta)^j*H₀) ∧
      (Pdown → ∀ i : ι, ∀ j : ℕ,
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ),
          (if z.1 ∈ D then max (k-u i z) 0 else 0) ≤ (1-eta)^j*H₀)) ∧
    (∀ e : ℝ, 0 < e → ∃ j : ℕ, ∃ r₀ : ℝ,
      (1-eta)^j*H₀ < e ∧ 0 < Tj j ∧ Tj j/2 < R/4 ∧ 0 < r₀ ∧
      let τ : ℝ := t₀+Tj j/2
      τ ∈ Ioo (t₀-R/4) (t₀+R/4) ∧
      Ioo (τ-2*Tj j) τ = Ioo (t₀-3*Tj j/2) (t₀+Tj j/2) ∧
      (∀ r : ℝ, 0 < r → r < r₀ →
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r) ⊆
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ) ∧
      (Pup → ∀ i : ι, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r)),
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ e) ∧
      (Pdown → ∀ i : ι, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r)),
          (if z.1 ∈ D then max (k-u i z) 0 else 0) ≤ e)) ∧
    (Pup → ∀ i : ι, Tendsto (fun r : ℝ =>
      essSup (fun z => ENNReal.ofReal (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r) ×ˢ Ioo (t₀-r) (t₀+r)))) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
    (Pdown → ∀ i : ι, Tendsto (fun r : ℝ =>
      essSup (fun z => ENNReal.ofReal (if z.1 ∈ D then max (k-u i z) 0 else 0))
        ((volume : Measure (PParabolic.Space n × ℝ)).restrict
          ((D ∩ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r) ×ˢ Ioo (t₀-r) (t₀+r)))) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) := by
  dsimp only
  let H₀ : ℝ := 2*M+|k|+1
  let Tj : ℕ → ℝ := fun j => c*((((1-eta)^j)*H₀)^(2-p.val))*((sigma^j*rho₀)^p.val)
  have hH₀ : 0 < H₀ := by dsimp [H₀]; linarith [abs_nonneg k]
  have hTend' : Tendsto Tj atTop (𝓝 0) := by simpa [Tj,H₀] using hTend
  have hTauDown : ∀ τ : ℝ, t₀-R/4 < τ → τ < t₀+R/4 →
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ
        Ioo (τ-2*(c*(2*M+|(-k)|+1)^(2-p.val)*rho₀^p.val)) τ) ⊆ Q := by
    simpa only [abs_neg] using hTau
  have hNegEq (i : ι) (z : PParabolic.Space n × ℝ) :
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (fun z => -u i z) (-k) z =
        (if z.1 ∈ D then max (k-u i z) 0 else 0) := by
    by_cases hz : z.1 ∈ D
    · have harg : -u i z - -k = k-u i z := by ring
      simp [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation,hz,harg]
    · simp [PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation,hz]
  have hIterUp : Pup → ∀ τ : ℝ, t₀-R/4 < τ → τ < t₀+R/4 → ∀ i : ι, ∀ j : ℕ,
      ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ (1-eta)^j*H₀ := by
    intro hp
    obtain ⟨hLocal,hLeb,hsup,hbound⟩ := hUp hp
    have hIter := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_iteration_at_all_top_times p ι Q hQopen x t₀ R rstar D k M hM
      sign hsign horth eta delta epsilon b c lambda sigma rho₀ heta heta1 hsigma hsigma8
      hlambda0 hcpos hrho₀ hrstar hcond hc hlambda hTau hPOS u hLocal hLeb hsup hbound
    intro τ htlo hthi i j
    simpa [Tj,H₀] using (hIter τ htlo hthi i).1 j
  have hIterDown : Pdown → ∀ τ : ℝ, t₀-R/4 < τ → τ < t₀+R/4 → ∀ i : ι, ∀ j : ℕ,
      ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ),
        (if z.1 ∈ D then max (k-u i z) 0 else 0) ≤ (1-eta)^j*H₀ := by
    intro hp
    obtain ⟨hLocal,hLeb,hsup,hbound⟩ := hDown hp
    have hbound' : ∀ i, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict Q,
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (fun z => -u i z) (-k) z ≤ M+|(-k)| := by
      intro i
      simpa only [abs_neg] using hbound i
    have hIter := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_iteration_at_all_top_times p ι Q hQopen x t₀ R rstar D (-k) M hM
      sign hsign horth eta delta epsilon b c lambda sigma rho₀ heta heta1 hsigma hsigma8
      hlambda0 hcpos hrho₀ hrstar hcond hc hlambda hTauDown hPOS (fun i z => -u i z)
      hLocal hLeb hsup hbound'
    intro τ htlo hthi i j
    have hh : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (fun z => -u i z) (-k) z ≤ (1-eta)^j*H₀ := by
      simpa [Tj,H₀,abs_neg] using (hIter τ htlo hthi i).1 j
    filter_upwards [hh] with z hz
    simpa only [hNegEq] using hz
  have hchoice : ∀ e : ℝ, 0 < e → ∃ j : ℕ, ∃ r₀ : ℝ,
      (1-eta)^j*H₀ < e ∧ 0 < Tj j ∧ Tj j/2 < R/4 ∧ 0 < r₀ ∧
      let τ : ℝ := t₀+Tj j/2
      τ ∈ Ioo (t₀-R/4) (t₀+R/4) ∧
      Ioo (τ-2*Tj j) τ = Ioo (t₀-3*Tj j/2) (t₀+Tj j/2) ∧
      (∀ r : ℝ, 0 < r → r < r₀ →
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r) ⊆
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (τ-2*Tj j) τ) ∧
      (Pup → ∀ i : ι, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r)), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ e) ∧
      (Pdown → ∀ i : ι, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r)),
          (if z.1 ∈ D then max (k-u i z) 0 else 0) ≤ e) := by
    intro e he
    obtain ⟨j,hH,hTpos,hTsmall,htau,hinterval,r₀,hr₀,hsub⟩ :=
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_boundary_choose_index p x t₀ R eta sigma c rho₀ H₀ e hR heta heta1
        hsigma hcpos hrho₀ hH₀ he hTend'
    refine ⟨j,r₀,hH,hTpos,hTsmall,hr₀,htau,hinterval,hsub,?_,?_⟩
    · intro hp i r hr hrr
      have hμ : (volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r)) ≤
          (volume : Measure (PParabolic.Space n × ℝ)).restrict
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (t₀+Tj j/2-2*Tj j) (t₀+Tj j/2)) :=
        Measure.restrict_mono (hsub r hr hrr) le_rfl
      have hh := hIterUp hp (t₀+Tj j/2) htau.1 htau.2 i j
      filter_upwards [ae_mono hμ hh] with z hz
      exact le_trans hz hH.le
    · intro hp i r hr hrr
      have hμ : (volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r)) ≤
          (volume : Measure (PParabolic.Space n × ℝ)).restrict
            (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*(sigma^j*rho₀)) ×ˢ Ioo (t₀+Tj j/2-2*Tj j) (t₀+Tj j/2)) :=
        Measure.restrict_mono (hsub r hr hrr) le_rfl
      have hh := hIterDown hp (t₀+Tj j/2) htau.1 htau.2 i j
      filter_upwards [ae_mono hμ hh] with z hz
      exact le_trans hz hH.le
  have hUniformUp : Pup → ∀ e : ℝ, 0 < e → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ i : ι, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r)), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z ≤ e := by
    intro hp e he
    obtain ⟨j,r₀,_hH,_hTpos,_hTsmall,hr₀,_htau,_hint,_hsub,hup,_hdown⟩ := hchoice e he
    exact ⟨r₀,hr₀,hup hp⟩
  have hUniformDown : Pdown → ∀ e : ℝ, 0 < e → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ i : ι, ∀ r : ℝ, 0 < r → r < r₀ →
        ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ×ˢ Ioo (t₀-r) (t₀+r)), (if z.1 ∈ D then max (k-u i z) 0 else 0) ≤ e := by
    intro hp e he
    obtain ⟨j,r₀,_hH,_hTpos,_hTsmall,hr₀,_htau,_hint,_hsub,_hup,hdown⟩ := hchoice e he
    exact ⟨r₀,hr₀,hdown hp⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [H₀] using hTau
  · simpa [Tj,H₀] using hTend'
  · intro τ htlo hthi
    exact ⟨fun hp => hIterUp hp τ htlo hthi,fun hp => hIterDown hp τ htlo hthi⟩
  · simpa [Tj,H₀] using hchoice
  · intro hp
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_ae_decay_to_esssup D x t₀
      (fun i z => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D (u i) k z) (hUniformUp hp)
  · intro hp
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_ae_decay_to_esssup D x t₀
      (fun i z => if z.1 ∈ D then max (k-u i z) 0 else 0) (hUniformDown hp)
end Wiener.Resolutivity.Dirichlet
