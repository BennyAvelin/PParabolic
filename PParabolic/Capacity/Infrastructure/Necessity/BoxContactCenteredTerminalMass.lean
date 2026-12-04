/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContactCutoffCancellation
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContactFluxAndProductTests
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
open Wiener.Comparison
namespace Wiener.Necessity

private theorem boxContact_cutoff_measure_lower {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (K : Set α) (hK : MeasurableSet K) (ζ : α → ℝ)
    (hζ0 : ∀ x, 0 ≤ ζ x) (hζK : ∀ x ∈ K, ζ x = 1) (hζi : Integrable ζ μ) :
    μ K ≤ ENNReal.ofReal (∫ x, ζ x ∂μ) := by
  have hlin := ofReal_integral_eq_lintegral_ofReal hζi (ae_of_all μ hζ0)
  rw [hlin]
  calc
    μ K = ∫⁻ x, K.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
      rw [lintegral_indicator hK]
      simp
    _ ≤ ∫⁻ x, ENNReal.ofReal (ζ x) ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ K
      · simp [hx, hζK x hx]
      · simp [hx]

theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_measure_bound_from_product_tests {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (K : Set α) (hK : MeasurableSet K) (B : ℝ)
    (ζ : ℕ → α → ℝ) (timeTerm flux : ℕ → ℝ)
    (hζ0 : ∀ (k : ℕ) (x : α), 0 ≤ ζ k x) (hζK : ∀ (k : ℕ) (x : α), x ∈ K → ζ k x = 1)
    (hζi : ∀ k, Integrable (ζ k) μ)
    (hidentity : ∀ k, (∫ x, ζ k x ∂μ) = -timeTerm k + flux k)
    (htime : ∀ k, |timeTerm k| ≤ B)
    (hflux : Tendsto flux atTop (𝓝 0)) :
    μ K ≤ ENNReal.ofReal B := by
  have hbound (k : ℕ) : μ K ≤ ENNReal.ofReal (∫ x, ζ k x ∂μ) :=
    Wiener.Necessity.boxContact_cutoff_measure_lower μ K hK (ζ k) (hζ0 k) (hζK k) (hζi k)
  have hfinite : μ K ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 0)
  have hreal (k : ℕ) : (μ K).toReal ≤ B + |flux k| := by
    have hnonneg : 0 ≤ ∫ x, ζ k x ∂μ := integral_nonneg (hζ0 k)
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound k)
    rw [ENNReal.toReal_ofReal hnonneg] at hm
    rw [hidentity k] at hm
    have ht := (abs_le.mp (htime k)).1
    have hf := le_abs_self (flux k)
    linarith
  have hlim : Tendsto (fun k => B + |flux k|) atTop (𝓝 B) := by
    simpa using tendsto_const_nhds.add hflux.abs
  have hrealB : (μ K).toReal ≤ B :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hreal)
  calc
    μ K = ENNReal.ofReal ((μ K).toReal) := (ENNReal.ofReal_toReal hfinite).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hrealB

theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_zero_of_uniform_linear_bound (m : ℝ≥0∞) (A : ℝ) (hA : 0 ≤ A)
    (hbound : ∀ ε : ℝ, 0 < ε → m ≤ ENNReal.ofReal (A*ε)) : m = 0 := by
  have hfinite : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 1 (by norm_num))
  have hm0 : 0 ≤ m.toReal := ENNReal.toReal_nonneg
  have hmzero : m.toReal = 0 := by
    by_contra hne
    have hmpos : 0 < m.toReal := lt_of_le_of_ne hm0 (Ne.symm hne)
    let ε : ℝ := m.toReal/(A+1)
    have hε : 0 < ε := div_pos hmpos (by linarith)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound ε hε)
    rw [ENNReal.toReal_ofReal (mul_nonneg hA hε.le)] at hreal
    dsimp [ε] at hreal
    have hden : 0 < A+1 := by linarith
    have hratio : A * (m.toReal/(A+1)) = (A*m.toReal)/(A+1) := by ring
    rw [hratio] at hreal
    have hineq := (le_div_iff₀ hden).mp hreal
    nlinarith
  calc
    m = ENNReal.ofReal m.toReal := (ENNReal.ofReal_toReal hfinite).symm
    _ = 0 := by simp [hmzero]

theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_step3_centered_zero_terminal_mass {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp : ℝ) (hR : 0 < R) (hbs : b < s)
    (hsT : s < T) (hamp : 0 < amp) (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i))
    let K : Set (PParabolic.Space n × ℝ) := C ×ˢ Set.Icc s T
    let ψ : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => amp)
    let d : PParabolic.CapacityDatum n := {
      radius := R
      bottom := b
      top := T+1
      height := amp
      compactSet := K
      radius_pos := hR
      bottom_lt_top := by linarith
      height_pos := hamp
      isCompact := (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc)).prod isCompact_Icc
      subset := by
        intro z hz
        rcases z with ⟨x,t⟩
        rcases hz with ⟨hx,ht⟩
        rcases ht with ⟨htlo,hthi⟩
        change x ∈ PParabolic.euclideanBall (n := n) R ∧ b < t ∧ t < T+1
        exact ⟨hCball hx, by constructor <;> linarith⟩
    }
    ∃! μ : Measure (PParabolic.Capacity.continuation d),
      (
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
          (fun z => (PParabolic.balayage p R b ψ z).toReal) G ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p R b ψ z).toReal) G φ.val)
            (volume.restrict (PParabolic.Capacity.continuation d)) ∧
          (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p R b ψ z).toReal) G φ.val z) =
            ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ)) ∧
      μ (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) = 0 ∧
      ∃ dlo dhi : PParabolic.Space n, ∃ B : ℝ, 0 < B ∧
        Bornology.IsBounded (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ∧
        closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ⊆ PParabolic.euclideanBall (n := n) R ∧
        ∀ ε : ℝ, 0 < ε → ∃ η : PParabolic.Space n → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
          tsupport η ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
          (∀ᶠ x in 𝓝ˢ C, η x = 1) ∧
          (∫ x, η x) ≤ (volume (PParabolic.Analysis.Comparison.spatialBox dlo dhi)).toReal ∧
          μ (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) ≤
            ENNReal.ofReal (4*B*ε*(∫ x, η x)) := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
  let K : Set (PParabolic.Space n × ℝ) := C ×ˢ Set.Icc s T
  let ψ : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => amp)
  let d : PParabolic.CapacityDatum n := {
    radius := R, bottom := b, top := T+1, height := amp, compactSet := K
    radius_pos := hR, bottom_lt_top := by linarith, height_pos := hamp
    isCompact := (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc)).prod isCompact_Icc
    subset := by
      intro z hz
      rcases z with ⟨x,t⟩
      rcases hz with ⟨hx,ht⟩
      change x ∈ PParabolic.euclideanBall (n := n) R ∧ b < t ∧ t < T+1
      exact ⟨hCball hx, by constructor <;> linarith [ht.1,ht.2]⟩ }
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z => (PParabolic.balayage p R b ψ z).toReal
  obtain ⟨_,_,_,_,hUnique⟩ := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d
  have hUniqueSource : ∃! μ : Measure U,
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) =
            ∫ z : U, φ.val z.val ∂μ := by
    simpa [U,P,d,PParabolic.Capacity.obstacle,ψ] using hUnique
  obtain ⟨μ,hμ,hμuniq⟩ := hUniqueSource
  have hKmeas : MeasurableSet (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ)) : Set U) := by
    apply MeasurableSet.preimage _ measurable_subtype_coe
    exact (isClosed_set_pi (fun i _ => isClosed_Icc)).measurableSet.prod (measurableSet_singleton T)
  obtain ⟨dlo,dhi,hD,hmargin,hcube,hcompact,hbounded,hball,B,hB,hdata⟩ :=
    PParabolic.Capacity.Internal.Necessity.box_contact_step3_source_cancellation_estimates hn p hp R b s T amp hR hbs hsT hamp lo hi hCInterior hCube hCball
  have hvolnonneg : 0 ≤ (volume (PParabolic.Analysis.Comparison.spatialBox dlo dhi)).toReal := ENNReal.toReal_nonneg
  have hmeasure : ∀ ε : ℝ, 0 < ε → ∃ η : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
      tsupport η ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ∧ (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ᶠ x in 𝓝ˢ C, η x = 1) ∧
      (∫ x, η x) ≤ (volume (PParabolic.Analysis.Comparison.spatialBox dlo dhi)).toReal ∧
      μ (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) ≤
        ENNReal.ofReal (4*B*ε*(∫ x, η x)) := by
    intro ε hε
    obtain ⟨N,δ,η,hN,hCN,hND,hδ,hbt,htop,htube,hreal,hη,hηc,hηsupp,hηrange,hηone,hvol,h,hh,hlim,θ,hθ⟩ := hdata ε hε
    have hsupp : tsupport η ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi := hηsupp.trans hND
    have htcont : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (θ k) := fun k => (hθ k).1
    have htcompact : ∀ k, HasCompactSupport (θ k) := fun k => (hθ k).2.1
    have htsupp : ∀ k, tsupport (θ k) ⊆ Set.Ioo (T-δ) (T+δ) := by
      intro k t ht
      have ht' := (hθ k).2.2.1 ht
      have hh' := (hh k).2
      constructor <;> linarith [ht'.1,ht'.2]
    have htbound : ∀ k t, ‖θ k t‖ ≤ 1 := by
      intro k t
      exact (hθ k).2.2.2.2.2.2.2.2.2.2.1 t
    have htzero : ∀ k t, 2*h k ≤ |t-T| → θ k t = 0 := by
      intro k t
      exact (hθ k).2.2.2.2.2.2.2.2.2.2.2 t
    obtain ⟨ν,⟨hνloc,hνreg,G,hG,hRiesz,hflux,hident⟩,_hνuniq⟩ :=
      PParabolic.Capacity.Internal.Necessity.box_contact_step3_source_flux_and_product_identities hn p hp R b s T amp hR hbs hsT hamp lo hi hCball
        (PParabolic.Analysis.Comparison.spatialBox dlo dhi) (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi) hcompact hball (T-δ) (T+δ)
        hbt (by linarith) (by linarith) htop η hη hηc hsupp h (fun k => (hh k).1) hlim θ htcont htcompact htsupp htbound htzero
    have hνeq : ν = μ := hμuniq ν ⟨hνloc,hνreg,G,hG,hRiesz⟩
    subst ν
    have hζ0 : ∀ (k : ℕ) (z : U), 0 ≤ η z.val.1 * θ k z.val.2 := by
      intro k z
      exact mul_nonneg (hηrange _).1 ((hθ k).2.2.2.2.1 _).1
    have hζK : ∀ (k : ℕ) (z : U), z ∈ (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ)) : Set U) → η z.val.1 * θ k z.val.2 = 1 := by
      intro k z hz
      have hηz : η z.val.1 = 1 := subset_of_mem_nhdsSet hηone hz.1
      have ht : z.val.2 = T := hz.2
      have hθT : θ k T = 1 := (hθ k).2.2.2.1 T ⟨by linarith [(hh k).1], by linarith [(hh k).1]⟩
      rw [hηz,ht,hθT,one_mul]
    have hζi : ∀ k, Integrable (fun z : U => η z.val.1 * θ k z.val.2) μ := fun k => (hident k).1
    have hidentity : ∀ k, (∫ z : U, η z.val.1 * θ k z.val.2 ∂μ) =
        -(∫ z in U, P z * (η z.1 * deriv (θ k) z.2)) +
          ∫ z in U, θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1) := fun k => (hident k).2.2
    have htime : ∀ k, |∫ z in U, P z * (η z.1 * deriv (θ k) z.2)| ≤ 4*B*ε*(∫ x, η x) := by
      intro k
      exact (hθ k).2.2.2.2.2.2.2.2.2.1
    have hm := PParabolic.Capacity.Internal.Necessity.box_contact_measure_bound_from_product_tests μ (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) hKmeas (4*B*ε*(∫ x, η x))
      (fun k z => η z.val.1 * θ k z.val.2)
      (fun k => ∫ z in U, P z * (η z.1 * deriv (θ k) z.2))
      (fun k => ∫ z in U, θ k z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (PParabolic.FunctionSpaces.smoothSpatialGradient η z.1))
      hζ0 hζK hζi hidentity htime hflux
    exact ⟨η,hη,hηc,hsupp,hηrange,hηone,hvol,hm⟩
  have hboundall : ∀ ε : ℝ, 0 < ε →
      μ (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) ≤
        ENNReal.ofReal ((4*B*(volume (PParabolic.Analysis.Comparison.spatialBox dlo dhi)).toReal)*ε) := by
    intro ε hε
    obtain ⟨η,_,_,_,_,_,hvol,hm⟩ := hmeasure ε hε
    refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg hB.le hε.le]
  have hzero : μ (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) = 0 :=
    PParabolic.Capacity.Internal.Necessity.box_contact_zero_of_uniform_linear_bound _ (4*B*(volume (PParabolic.Analysis.Comparison.spatialBox dlo dhi)).toReal)
      (by positivity) hboundall
  refine ⟨μ,⟨hμ,hzero,dlo,dhi,B,hB,hbounded,hball,hmeasure⟩,?_⟩
  intro ν hν
  exact hμuniq ν hν.1

end Wiener.Necessity
end
