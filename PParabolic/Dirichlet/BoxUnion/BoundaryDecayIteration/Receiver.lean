/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.GoodTimes
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Clock
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Geometry
import PParabolic.Supersolutions.Majorants
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_receiver_from_local {n : ℕ} (p : PParabolic.Exponent)
    {Q : Set (PParabolic.Space n × ℝ)} (hQopen : IsOpen Q)
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ) (k : ℝ)
    (x : PParabolic.Space n) (r r₀ T T₀ t₀ H rstar : ℝ) (sign : Fin n → ℝ)
    (eta delta epsilon b c lambda : ℝ)
    (heta : 0 < eta) (hH : 0 < H) (hr : 0 < r) (hT : 0 < T)
    (hrle : r ≤ r₀) (hTle : T ≤ T₀) (hrstar : r < rstar)
    (hc : c = if 2 < p.val then b^(p.val-2)*eta^(2-p.val)*delta else delta)
    (hlambda : lambda = if 2 ≤ p.val then (1/2:ℝ) else 1-epsilon)
    (hclock : T = c*H^(2-p.val)*r^p.val)
    (hsign : ∀ i, sign i = -1 ∨ sign i = 1)
    (horth : ∀ y : PParabolic.Space n,
      (∀ i, 0 < sign i*(y i-x i) ∧ sign i*(y i-x i) < rstar) → y ∉ D)
    (hLocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k))
    (hLeb : (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
    ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
      Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
      ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
        Tendsto (fun h : ℝ => (2*h)⁻¹ *
          ∫ t in Set.Ioo (s'-h) (s'+h),
            ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k))
    (hsup : PParabolic.IsWeakSupersolution p Q
      (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z))
    (hQ : closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r₀) ×ˢ Ioo (t₀-2*T₀) t₀) ⊆ Q)
    (hbound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r) ×ˢ Ioo (t₀-2*T) t₀), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ H)
    (hGood : ∀ {n : ℕ} (p : PParabolic.Exponent) {Q : Set (PParabolic.Space n × ℝ)} (v : PParabolic.Space n × ℝ → ℝ),
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q v →
      (fun (Q' : Set (PParabolic.Space n × ℝ)) (v' : PParabolic.Space n × ℝ → ℝ) =>
    ∀ (x' : PParabolic.Space n) (r' a' b' : ℝ), 0 < r' → a' < b' →
      Metric.closedBall x' r' ×ˢ Set.Icc a' b' ⊆ Q' →
      ∀ᵐ s' ∂(volume : Measure ℝ).restrict (Set.Ioo a' b'),
        Tendsto (fun h : ℝ => (2*h)⁻¹ *
          ∫ t in Set.Ioo (s'-h) (s'+h),
            ∫ x in Metric.closedBall x' r', |v' (x,t)-v' (x,s')|)
          (nhdsWithin 0 (Ioi 0)) (𝓝 0)) Q v →
      ∀ (x : PParabolic.Space n) {r a b : ℝ}, 0 < r → a < b →
      IsCompact (closure (PParabolic.spaceTimeCylinder (Metric.ball x (2*r)) a b)) →
      closure (PParabolic.spaceTimeCylinder (Metric.ball x (2*r)) a b) ⊆ Q →
      ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo a b),
        Integrable (fun y : PParabolic.Space n => v (y,s)) (volume.restrict (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)) ∧
        (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo s (s+h), ∫ y in PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r, |v (y,t)-v (y,s)|) < e*h))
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
            eta*M ≤ u z) ) :
    (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ∩ {y : PParabolic.Space n |
      ∀ i, 0 < sign i*(y i-x i) ∧ sign i*(y i-x i) < rstar})).toReal =
        (1/2:ℝ)^n * (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)).toReal ∧
    ∃ s : ℕ → ℝ, StrictMono s ∧ Tendsto s atTop (𝓝 (t₀-T)) ∧
      (∀ m, t₀-2*T < s m ∧ s m < t₀-T ∧
        closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r)) ×ˢ Icc (s m) (s m+T) ⊆ Q ∧
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r) ×ˢ Ioo (s m) (s m+T)),
          0 ≤ H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z) ∧
        Integrable (fun y : PParabolic.Space n => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,s m))
          (volume.restrict (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)) ∧
        (∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h < d →
          (∫ t in Ioo (s m) (s m+h), ∫ y in PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r,
            |(H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,t))-
              (H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,s m))|) < e*h) ∧
        (1/2:ℝ)^(n+1) * (volume (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r)).toReal ≤
          volume.real (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x r ∩ {y | H ≤ H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k (y,s m)}) ∧
        (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
          (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (2*r) ×ˢ Ioo (s m+lambda*T) (s m+T)),
          eta*H ≤ H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z)) ∧
      Ioo (t₀-(1-lambda)*T) t₀ ⊆ ⋃ m, Ioo (s m+lambda*T) (s m+T) ∧
      (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (2*r) ×ˢ Ioo (t₀-(1-lambda)*T) t₀),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ (1-eta)*H) := by
  let s₀ : ℝ := t₀-(3/2:ℝ)*T
  have hlo : t₀-2*T < s₀ := by dsimp [s₀]; linarith
  have hhi : s₀ < t₀-T := by dsimp [s₀]; linarith
  have hgeom := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_enlarged_receiver_geometry x (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k)
    Q r r₀ T T₀ t₀ s₀ H hr hrle hTle hlo hhi hQ hbound
  obtain ⟨hmeasure,s,hmono,hlim,hs⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_select_reflected_donor_times p D u k
    x r H t₀ T rstar sign hr hT hrstar hsign horth hLocal hLeb hgeom.2.2.1 hgeom.2.1 hGood
  have hreceiver : ∀ m, ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (2*r) ×ˢ Ioo (s m+lambda*T) (s m+T)),
        eta*H ≤ H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z := by
    intro m
    obtain ⟨hlo', hhi', hint, htrace, hdonor⟩ := hs m
    have hg := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_enlarged_receiver_geometry x (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k)
      Q r r₀ T T₀ t₀ (s m) H hr hrle hTle hlo' hhi' hQ hbound
    have hclock' : (if 2 < p.val then
        b^(p.val-2)*(eta*H)^(2-p.val)*delta*r^p.val
        else if p.val = 2 then delta*r^(2:ℝ)
        else delta*H^(2-p.val)*r^p.val) = T := by
      have hscale := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.clock_scale p.val eta delta b H r heta hH
      rw [← hc, ← hclock] at hscale
      simpa only [Real.rpow_two] using hscale
    have hres := hPOS x (s m) H r hH hr Q hQopen
      (fun z => H-PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z) hsup
    dsimp only at hres
    rw [hclock', ← hlambda] at hres
    simp only [← PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff, ofPred_mem_eq] at hres
    exact hres hg.2.2.2 hg.1 hint htrace hdonor
  have hcover := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_good_times_cover_receiver (lambda := lambda) (fun m => (hs m).2.1) hlim
  have hmeas : MeasurableSet (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (2*r)) := by
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _).measurableSet
  have hunion := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_ae_receiver_union hmeas
    (fun z => PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k z ≤ (1-eta)*H)
    (fun m => Ioo (s m+lambda*T) (s m+T)) (fun _ => measurableSet_Ioo) hcover (by
      intro m
      filter_upwards [hreceiver m] with z hz
      nlinarith)
  refine ⟨hmeasure,s,hmono,hlim,?_,hcover,hunion⟩
  intro m
  obtain ⟨hlo', hhi', hint, htrace, hdonor⟩ := hs m
  have hg := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_enlarged_receiver_geometry x (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34BoundaryTruncation D u k)
    Q r r₀ T T₀ t₀ (s m) H hr hrle hTle hlo' hhi' hQ hbound
  exact ⟨hlo', hhi', hg.1, hg.2.2.2, hint, htrace, hdonor, hreceiver m⟩
end Wiener.Resolutivity.Dirichlet
