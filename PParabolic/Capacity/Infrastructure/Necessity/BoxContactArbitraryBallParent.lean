/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Scaling.ScaledSourceMeasureProperties
public import PParabolic.Capacity.Infrastructure.Necessity.BoxContactCenteredTerminalMass
public import PParabolic.Obstacle.Reduction.BalayageSpatialTranslation
public import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Obstacle.Capacity.SuperToWeak
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
public import PParabolic.Supersolutions.RieszMeasure.SourceSupport
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
open Wiener.Comparison
namespace Wiener.LocalEnergy.Weak

/-- Spatial translation identifies the two open measure carriers. -/
private theorem translate_open_measure_homeomorph {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (z0 : PParabolic.Space n × ℝ)
    (μ : Measure U) [IsLocallyFiniteMeasure μ] [μ.Regular] :
    let V := (fun z => z0+z) ⁻¹' U
    ∃ e : U ≃ₜ V,
      (∀ x : U, (e x).val = -z0+x.val) ∧
      (∀ x : V, (e.symm x).val = z0+x.val) ∧
      IsLocallyFiniteMeasure (Measure.map e μ) ∧ (Measure.map e μ).Regular ∧
      (∀ S : Set V, MeasurableSet S →
        Measure.map e μ S = μ {x : U | e x ∈ S}) := by
  let V : Set (PParabolic.Space n × ℝ) := (fun z => z0+z) ⁻¹' U
  have hc (z : PParabolic.Space n × ℝ) : z0+(-z0+z)=z := by abel
  let e : U ≃ₜ V := {
    toFun := fun x => ⟨-z0+x.val, by change z0+(-z0+x.val) ∈ U; rw [hc]; exact x.property⟩
    invFun := fun x => ⟨z0+x.val,x.property⟩
    left_inv := fun x => by apply Subtype.ext; change z0+(-z0+x.val)=x.val; abel
    right_inv := fun x => by apply Subtype.ext; change -z0+(z0+x.val)=x.val; abel
    continuous_toFun := (continuous_const.add continuous_subtype_val).subtype_mk
      (fun x => by change z0+(-z0+x.val) ∈ U; rw [hc]; exact x.property)
    continuous_invFun := (continuous_const.add continuous_subtype_val).subtype_mk
      (fun x => x.property) }
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let : LocallyCompactSpace V := hV.locallyCompactSpace
  let : IsFiniteMeasureOnCompacts (Measure.map e μ) := Measure.IsFiniteMeasureOnCompacts.map μ e
  have hloc : IsLocallyFiniteMeasure (Measure.map e μ) := inferInstance
  have hreg : (Measure.map e μ).Regular := Measure.Regular.map e
  refine ⟨e,?_,?_,hloc,hreg,?_⟩
  · intro x; rfl
  · intro x; rfl
  · intro S hS
    exact Measure.map_apply e.measurable hS


private theorem translation_restrict_volume_source {n : ℕ} (z0 : PParabolic.Space n × ℝ)
    (U : Set (PParabolic.Space n × ℝ)) :
    Measure.map (fun z => z0+z) (volume.restrict ((fun z => z0+z) ⁻¹' U)) =
      volume.restrict U := by
  have hglobal0 := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict z0.1 z0.2
    zero_lt_one zero_lt_one univ univ
  simp only [preimage_univ, Measure.restrict_univ] at hglobal0
  have hfun : (fun z => z0+z) = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 := by
    funext z
    cases z with
    | mk x t =>
      apply Prod.ext <;> simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime]
  have hglobal : Measure.map (fun z => z0+z) volume = volume := by
    rw [hfun]
    simpa only [one_pow, one_mul, inv_one, ENNReal.ofReal_one, one_smul,
      ← Measure.volume_eq_prod] using hglobal0
  have h := (Homeomorph.addLeft z0).toMeasurableEquiv.restrict_map volume U
  change (Measure.map (fun z => z0+z) volume).restrict U =
    Measure.map (fun z => z0+z) (volume.restrict ((fun z => z0+z) ⁻¹' U)) at h
  rw [← h, hglobal]


/-- Translation transports the weak Riesz test identity to the pushforward measure. -/
private theorem translated_riesz_test_identity {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (z0 : PParabolic.Space n × ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (μ : Measure U)
    (hrep : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z) = ∫ z : U, ψ.val z.val ∂μ)
    (E : U ≃ₜ ((fun z => z0+z) ⁻¹' U))
    (hE : ∀ x : U, (E x).val = -z0+x.val) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule ((fun z => z0+z) ⁻¹' U),
      (∫ z in ((fun z => z0+z) ⁻¹' U),
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z0+z)) (fun z => G (z0+z)) φ.val z) =
      ∫ z : ((fun z => z0+z) ⁻¹' U), φ.val z.val ∂Measure.map E μ := by
  intro φ
  let e := Homeomorph.addLeft z0
  let ψf := PParabolic.Equation.LocalEnergy.Scaling.pushedTest z0.1 z0.2 1 1 φ
  have he : ψf = φ.val ∘ e.symm := by
    funext z
    simp only [ψf, PParabolic.Equation.LocalEnergy.Scaling.pushedTest, inv_one, one_smul, div_one, Function.comp_apply]
    change φ.val (z.1-z0.1,z.2-z0.2) = φ.val (-z0+z)
    have hp : (z.1-z0.1,z.2-z0.2) = -z0+z := by
      apply Prod.ext
      · change z.1-z0.1 = -z0.1+z.1
        rw [sub_eq_add_neg, add_comm]
      · change z.2-z0.2 = -z0.2+z.2
        rw [sub_eq_add_neg, add_comm]
    exact congrArg φ.val hp
  have hψ : ψf ∈ PParabolic.Analysis.smoothTestSubmodule U := by
    refine ⟨φ.property.1.comp (by fun_prop), ?_, ?_⟩
    · rw [he]
      exact φ.property.2.1.comp_homeomorph e.symm
    · rw [he, tsupport_comp_eq_preimage]
      intro z hz
      have ht := φ.property.2.2 hz
      change e (e.symm z) ∈ U at ht
      simpa only [e.apply_symm_apply] using ht
  let ψ : PParabolic.Analysis.smoothTestSubmodule U := ⟨ψf,hψ⟩
  have hint : (∫ z in ((fun z => z0+z) ⁻¹' U),
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z0+z)) (fun z => G (z0+z)) φ z) =
      ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z := by
    have hi := e.measurableEmbedding.integral_map
      (μ := volume.restrict (e ⁻¹' U)) (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ)
    change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ y ∂Measure.map (fun z => z0+z)
      (volume.restrict ((fun z => z0+z) ⁻¹' U))) = _ at hi
    rw [translation_restrict_volume_source z0 U] at hi
    rw [hi]
    apply integral_congr_ae
    filter_upwards with z
    have hs := PParabolic.Equation.Internal.LocalEnergy.Scaling.weakIntegrand_scaled p z0.1 z0.2
      (R := 1) (T := 1) (K := 1) zero_lt_one zero_lt_one zero_lt_one
      (by simp) u G φ.property.1 z
    have hval : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue z0.1 z0.2 1 1 1 u = (fun z => u (z0+z)) := by
      funext z
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, inv_one, one_smul, one_mul]
      rfl
    have hgrad : PParabolic.Equation.LocalEnergy.Scaling.scaledGradient z0.1 z0.2 1 1 1 G = (fun z => G (z0+z)) := by
      funext z
      simp only [PParabolic.Equation.LocalEnergy.Scaling.scaledGradient, div_one, one_smul, one_mul]
      rfl
    rw [hval,hgrad] at hs
    have hfun : (fun y => z0+y) = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 := by
      funext y
      cases y with
      | mk x t =>
        apply Prod.ext <;> simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
          PParabolic.Equation.LocalEnergy.Scaling.affineTime]
    have hpoint : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 z = e z := by
      change PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 z = z0+z
      exact (congrFun hfun z).symm
    have htest : ψf = PParabolic.Equation.LocalEnergy.Scaling.pushedTest z0.1 z0.2 1 1 φ := rfl
    have hs' : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z0+z)) (fun z => G (z0+z)) φ z =
        1 / 1 * PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.LocalEnergy.Scaling.pushedTest z0.1 z0.2 1 1 φ)
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 z) := by
      simpa only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime,
        div_one, one_mul, one_smul] using hs
    change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z0+z)) (fun z => G (z0+z)) φ z =
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψf (e z)
    rw [htest]
    rw [hpoint] at hs'
    simpa only [div_one, inv_one, one_mul] using hs' 
  rw [hint, hrep ψ]
  have hmap := E.measurableEmbedding.integral_map (μ := μ)
    (fun z : ((fun z => z0+z) ⁻¹' U) => φ.val z.val)
  rw [hmap]
  apply integral_congr_ae
  filter_upwards with x
  rw [hE x]
  change ψf x.val = φ.val (-z0+x.val)
  rw [he]
  rfl

/-- The actual positive Riesz measure and physical gradient transport together. -/
private theorem translated_riesz_measure_representation {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (z0 : PParabolic.Space n × ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (μ : Measure U) [IsLocallyFiniteMeasure μ] [μ.Regular]
    (hrep : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z) = ∫ z : U, ψ.val z.val ∂μ) :
    let V := (fun z => z0+z) ⁻¹' U
    ∃ E : U ≃ₜ V,
      (∀ x : U, (E x).val = -z0+x.val) ∧
      (∀ x : V, (E.symm x).val = z0+x.val) ∧
      IsLocallyFiniteMeasure (Measure.map E μ) ∧ (Measure.map E μ).Regular ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V (fun z => u (z0+z)) (fun z => G (z0+z)) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z0+z)) (fun z => G (z0+z)) φ.val)
          (volume.restrict V) ∧
        (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z0+z)) (fun z => G (z0+z)) φ.val z) =
          ∫ z : V, φ.val z.val ∂Measure.map E μ) ∧
      (∀ S : Set V, MeasurableSet S →
        Measure.map E μ S = μ {x : U | E x ∈ S}) ∧
      (∀ ν : Measure V, IsLocallyFiniteMeasure ν → ν.Regular →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
          (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z0+z)) (fun z => G (z0+z)) φ.val z) =
            ∫ z : V, φ.val z.val ∂ν) → ν = Measure.map E μ) := by
  let V : Set (PParabolic.Space n × ℝ) := (fun z => z0+z) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hsuper : PParabolic.IsWeakSupersolutionWith p U u G := by
    refine ⟨hraw,?_⟩
    intro φ hφ
    rw [hrep φ]
    exact integral_nonneg (fun z => hφ z.val)
  have htrans := (PParabolic.IsWeakSupersolutionWith.Internal.translate (hu := hsuper) z0)
  obtain ⟨hint,_ν,_hνloc,_hνreg,_hνrep⟩ := (PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := htrans) hV)
  obtain ⟨E,hE,hEinv,hEloc,hEreg,hEmap⟩ := translate_open_measure_homeomorph U hU z0 μ
  have hnewrep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
      (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z0+z)) (fun z => G (z0+z)) φ.val z) =
        ∫ z : V, φ.val z.val ∂Measure.map E μ :=
    translated_riesz_test_identity p U z0 u G μ hrep E hE
  refine ⟨E,hE,hEinv,hEloc,hEreg,htrans.1.hasCoherentSpatialGradient,?_,hEmap,?_⟩
  · intro φ
    exact ⟨hint φ, hnewrep φ⟩
  · intro ν hνloc hνreg hνrep
    exact (PParabolic.IsWeakSupersolutionWith.Internal.original_measure_eq (hu := htrans) hV ν (Measure.map E μ) hνloc hνreg hEloc hEreg hνrep hnewrep)

/-- A source cube in an arbitrary ball becomes the corresponding centered cube. -/
theorem _root_.PParabolic.Capacity.Internal.LocalEnergy.Weak.box_contact_recenter_cube_source {n : ℕ}
    (R : ℝ) (center lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength (x-center) < R}) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
    let C' : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i-center i) (hi i-center i))
    (∀ x, x ∈ C' ↔ center+x ∈ C) ∧ (interior C').Nonempty ∧
    (∀ i j, (hi i-center i)-(lo i-center i) = (hi j-center j)-(lo j-center j)) ∧
    C' ⊆ PParabolic.euclideanBall (n := n) R := by
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
  let C' : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i-center i) (hi i-center i))
  have hmem (x : PParabolic.Space n) : x ∈ C' ↔ center+x ∈ C := by
    change (∀ i ∈ Set.univ, lo i-center i ≤ x i ∧ x i ≤ hi i-center i) ↔
      (∀ i ∈ Set.univ, lo i ≤ center i+x i ∧ center i+x i ≤ hi i)
    constructor <;> intro h i hi' <;> have h' := h i hi' <;> constructor <;> linarith [h'.1,h'.2]
  have hinside : (interior C').Nonempty := by
    obtain ⟨x,hx⟩ := hCInterior
    let e := Homeomorph.addLeft center
    have hopen : IsOpen (e ⁻¹' interior C) := isOpen_interior.preimage e.continuous
    have hsub : e ⁻¹' interior C ⊆ C' := by
      intro y hy
      apply (hmem y).2
      exact interior_subset hy
    have hm : -center+x ∈ e ⁻¹' interior C := by
      change center+(-center+x) ∈ interior C
      rwa [add_neg_cancel_left]
    exact ⟨-center+x, interior_maximal hsub hopen hm⟩
  refine ⟨hmem,hinside,?_,?_⟩
  · intro i j
    have hh := hCube i j
    linarith
  · intro x hx
    have hh := hball ((hmem x).1 hx)
    change PParabolic.spatialLength (center+x-center) < R at hh
    change PParabolic.spatialLength x < R
    have he : center+x-center=x := by abel
    rwa [he] at hh

/-- The box source Riesz measure is pushed to the original arbitrary ball. -/
theorem _root_.PParabolic.Capacity.Internal.LocalEnergy.Weak.box_contact_arbitrary_ball_riesz_transport {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp : ℝ) (hR : 0 < R) (hbs : b < s) (hsT : s < T) (hamp : 0 < amp)
    (center lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength (x-center) < R}) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
    let C' : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i-center i) (hi i-center i))
    let ψ' : PParabolic.Space n × ℝ → ℝ := (C' ×ˢ Set.Icc s T).indicator (fun _ => amp)
    let U : Set (PParabolic.Space n × ℝ) := (fun z => ((-center,0) : PParabolic.Space n × ℝ)+z) ⁻¹' PParabolic.Analysis.Comparison.continuationCylinder R b
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    let P : PParabolic.Space n × ℝ → EReal := PParabolic.Analysis.Comparison.lowerRegularization
      {z | PParabolic.spatialLength (z.1-center) < R ∧ b < z.2}
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p {z | PParabolic.spatialLength (z.1-center) < R ∧ b < z.2} ψ)
    ∃ μ : Measure (PParabolic.Analysis.Comparison.continuationCylinder R b),
      IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      μ (Subtype.val ⁻¹' (C' ×ˢ ({T} : Set ℝ))) = 0 ∧
      ∃ E : (PParabolic.Analysis.Comparison.continuationCylinder R b) ≃ₜ U, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        U = {z | PParabolic.spatialLength (z.1-center) < R ∧ b < z.2} ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Analysis.Comparison.continuationCylinder R b)
          (fun z => (PParabolic.balayage p R b ψ' z).toReal) G ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder R b),
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (PParabolic.balayage p R b ψ' z).toReal) G φ.val)
            (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∫ z in PParabolic.Analysis.Comparison.continuationCylinder R b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p R b ψ' z).toReal) G φ.val z) =
            ∫ z : PParabolic.Analysis.Comparison.continuationCylinder R b, φ.val z.val ∂μ) ∧
        (∀ x : PParabolic.Analysis.Comparison.continuationCylinder R b, (E x).val = ((center,0) : PParabolic.Space n × ℝ)+x.val) ∧
        (∀ z ∈ U, PParabolic.balayage p R b ψ' (((-center,0) : PParabolic.Space n × ℝ)+z) = P z) ∧
        (∀ z ∈ U, 0 ≤ (P z).toReal ∧ (P z).toReal ≤ amp) ∧
        IsLocallyFiniteMeasure (Measure.map E μ) ∧ (Measure.map E μ).Regular ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U
          (fun z => (PParabolic.balayage p R b ψ' (((-center,0) : PParabolic.Space n × ℝ)+z)).toReal)
          (fun z => G (((-center,0) : PParabolic.Space n × ℝ)+z)) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p R b ψ' (((-center,0) : PParabolic.Space n × ℝ)+z)).toReal)
            (fun z => G (((-center,0) : PParabolic.Space n × ℝ)+z)) φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
            (fun z => (PParabolic.balayage p R b ψ' (((-center,0) : PParabolic.Space n × ℝ)+z)).toReal)
            (fun z => G (((-center,0) : PParabolic.Space n × ℝ)+z)) φ.val z) =
            ∫ z : U, φ.val z.val ∂Measure.map E μ) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (fun z => (P z).toReal)
          (fun z => G (((-center,0) : PParabolic.Space n × ℝ)+z)) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (P z).toReal)
            (fun z => G (((-center,0) : PParabolic.Space n × ℝ)+z)) φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (P z).toReal)
            (fun z => G (((-center,0) : PParabolic.Space n × ℝ)+z)) φ.val z) =
              ∫ z : U, φ.val z.val ∂Measure.map E μ) ∧
        (Measure.map E μ) (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) = 0 ∧
        (∀ ν : Measure U, IsLocallyFiniteMeasure ν → ν.Regular →
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z => (PParabolic.balayage p R b ψ' (((-center,0) : PParabolic.Space n × ℝ)+z)).toReal)
              (fun z => G (((-center,0) : PParabolic.Space n × ℝ)+z)) φ.val z) =
                ∫ z : U, φ.val z.val ∂ν) → ν = Measure.map E μ) ∧
        (∀ ν : Measure U, IsLocallyFiniteMeasure ν → ν.Regular →
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (P z).toReal)
              (fun z => G (((-center,0) : PParabolic.Space n × ℝ)+z)) φ.val z) =
                ∫ z : U, φ.val z.val ∂ν) → ν = Measure.map E μ) ∧
        (∀ ν : Measure U, IsLocallyFiniteMeasure ν → ν.Regular →
          (∀ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (fun z => (P z).toReal) H →
            (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
              (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (P z).toReal) H φ.val z) =
                ∫ z : U, φ.val z.val ∂ν) → ν = Measure.map E μ)) := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
  let C' : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i-center i) (hi i-center i))
  let ψ' : PParabolic.Space n × ℝ → ℝ := (C' ×ˢ Set.Icc s T).indicator (fun _ => amp)
  let U : Set (PParabolic.Space n × ℝ) := (fun z => ((-center,0) : PParabolic.Space n × ℝ)+z) ⁻¹' PParabolic.Analysis.Comparison.continuationCylinder R b
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
  let P : PParabolic.Space n × ℝ → EReal := PParabolic.Analysis.Comparison.lowerRegularization
      {z | PParabolic.spatialLength (z.1-center) < R ∧ b < z.2}
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p {z | PParabolic.spatialLength (z.1-center) < R ∧ b < z.2} ψ)
  let Uc : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let z0 : PParabolic.Space n × ℝ := (-center,0)
  let Pc : PParabolic.Space n × ℝ → ℝ := fun z => (PParabolic.balayage p R b ψ' z).toReal
  obtain ⟨hmem,hinterior,hcube,hcenterball⟩ := PParabolic.Capacity.Internal.LocalEnergy.Weak.box_contact_recenter_cube_source R center lo hi hCInterior hCube hball
  let d : PParabolic.CapacityDatum n := {
    radius := R, bottom := b, top := T+1, height := amp, compactSet := C' ×ˢ Set.Icc s T
    radius_pos := hR, bottom_lt_top := by linarith, height_pos := hamp
    isCompact := (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc)).prod isCompact_Icc
    subset := by
      intro z hz
      rcases hz with ⟨hx,ht⟩
      change z.1 ∈ PParabolic.euclideanBall (n := n) R ∧ b < z.2 ∧ z.2 < T+1
      exact ⟨hcenterball hx, by constructor <;> linarith [ht.1,ht.2]⟩ }
  obtain ⟨μ, ⟨⟨hμloc,hμreg,G,hG,hrep⟩,hμzero,_⟩,_hμuniq⟩ :=
    PParabolic.Capacity.Internal.Necessity.box_contact_step3_centered_zero_terminal_mass hn p hp R b s T amp hR hbs hsT hamp
      (fun i => lo i-center i) (fun i => hi i-center i) hinterior hcube hcenterball
  change Measure Uc at μ
  obtain ⟨_,hweak,hbounds,_,_⟩ := PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p hp d
  have hmeas : AEStronglyMeasurable Pc (volume.restrict Uc) := by
    simpa [Uc,Pc,d,PParabolic.Capacity.continuation,PParabolic.Capacity.obstacle,ψ'] using hweak.1.1
  have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Uc Pc G := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hmeas hG
  have hUcopen : IsOpen Uc := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hVeq : U = {z : PParabolic.Space n × ℝ | PParabolic.spatialLength (z.1-center) < R ∧ b < z.2} := by
    ext z
    change (PParabolic.spatialLength (-center+z.1) < R ∧ b < (0+z.2)) ↔
      (PParabolic.spatialLength (z.1-center) < R ∧ b < z.2)
    have he : -center+z.1 = z.1-center := by abel
    simp [he]
  have hμloc' : IsLocallyFiniteMeasure μ := hμloc
  have hμreg' : μ.Regular := hμreg
  obtain ⟨E,hE,hEinv,hEloc,hEreg,hEG,hErep,hEmap,hEuniq⟩ :=
    @Wiener.LocalEnergy.Weak.translated_riesz_measure_representation n p Uc hUcopen z0 Pc G hraw μ hμloc' hμreg' (fun φ => (hrep φ).2)
  have hP : ∀ z ∈ U, PParabolic.balayage p R b ψ' (z0+z) = P z := by
    intro z hz
    have hz' : z0+z ∈ Uc := by
      change PParabolic.spatialLength (-center+z.1) < R ∧ b < (0+z.2)
      have hzo : z ∈ {w : PParabolic.Space n × ℝ | PParabolic.spatialLength (w.1-center) < R ∧ b < w.2} := by
        rwa [← hVeq]
      have he : -center+z.1=z.1-center := by abel
      simpa [he] using hzo
    have h := PParabolic.Obstacle.Internal.Comparison.box_obstacle_balayage_arbitrary_ball_translate p R b s T amp center lo hi (z0+z) hz'
    change PParabolic.balayage p R b ψ' (z0+z) = P (((center,0) : PParabolic.Space n × ℝ)+(z0+z)) at h
    have he : ((center,0) : PParabolic.Space n × ℝ)+(z0+z) = z := by
      have hzero : ((center,0) : PParabolic.Space n × ℝ)+z0 = 0 := by
        apply Prod.ext <;> simp [z0]
      rw [← add_assoc,hzero,zero_add]
    simpa only [he] using h
  have hsourceBound : ∀ z ∈ U, 0 ≤ (P z).toReal ∧ (P z).toReal ≤ amp := by
    intro z hz
    have hz' : z0+z ∈ Uc := hz
    have hb := hbounds ⟨z0+z,hz'⟩
    have he := hP z hz
    simpa [d,PParabolic.Capacity.obstacle,ψ',he] using hb
  have hEzero : (Measure.map E μ) (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) = 0 := by
    have hmeas : MeasurableSet (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ)) : Set U) :=
      ((isClosed_set_pi (fun i _ => isClosed_Icc)).measurableSet.prod (measurableSet_singleton T)).preimage measurable_subtype_coe
    rw [hEmap _ hmeas]
    have heq : {x : Uc | E x ∈ (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ)) : Set U)} =
        (Subtype.val ⁻¹' (C' ×ˢ ({T} : Set ℝ)) : Set Uc) := by
      ext x
      change ((E x).val.1 ∈ C ∧ (E x).val.2 = T) ↔ (x.val.1 ∈ C' ∧ x.val.2 = T)
      rw [hE x]
      have hneg : -z0 = ((center,0) : PParabolic.Space n × ℝ) := by simp [z0]
      rw [hneg]
      simp only [Prod.fst_add,Prod.snd_add,zero_add]
      rw [hmem]
    rw [heq]
    exact hμzero
  have hUopen : IsOpen U := hUcopen.preimage (continuous_const.add continuous_id)
  have hcoherent (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (fun z => Pc (z0+z)) H ↔
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (fun z => (P z).toReal) H := by
    have hvalue (D : Set (PParabolic.Space n)) (hD : IsOpen D) (t₁ t₂ : ℝ) (ht : t₁ < t₂)
        (hsub : closure (PParabolic.spaceTimeCylinder D t₁ t₂) ⊆ U) :
        (fun z => Pc (z0+z)) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t₁ t₂] (fun z => (P z).toReal) := by
      have hmeas : MeasurableSet (PParabolic.spaceTimeCylinder D t₁ t₂) := hD.measurableSet.prod measurableSet_Ioo
      have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t₁ t₂ = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D t₁ t₂) := by
        simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [hmeasure]
      filter_upwards [ae_restrict_mem hmeas] with z hz
      have hzU := hsub (subset_closure hz)
      dsimp [Pc]
      rw [hP z hzU]
    constructor <;> intro hH <;> refine ⟨hH.1,?_⟩
    · intro D hD t₁ t₂ ht hc hsub
      exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hH.2 D hD t₁ t₂ ht hc hsub)) (hvalue D hD t₁ t₂ ht hsub) (Eventually.of_forall fun _ => rfl))
    · intro D hD t₁ t₂ ht hc hsub
      exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hH.2 D hD t₁ t₂ ht hc hsub)) (hvalue D hD t₁ t₂ ht hsub).symm (Eventually.of_forall fun _ => rfl))
  have hsourceG := (hcoherent (fun z => G (z0+z))).1 hEG
  have hsourceRep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (P z).toReal)
        (fun z => G (z0+z)) φ.val) (volume.restrict U) ∧
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (P z).toReal)
        (fun z => G (z0+z)) φ.val z) = ∫ z : U, φ.val z.val ∂Measure.map E μ := by
    intro φ
    have hae : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (P z).toReal) (fun z => G (z0+z)) φ.val =ᵐ[volume.restrict U]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => Pc (z0+z)) (fun z => G (z0+z)) φ.val := by
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
      have heq : (P z).toReal = Pc (z0+z) := by
        dsimp [Pc]
        rw [hP z hz]
      unfold PParabolic.Equation.LocalEnergy.Weak.weakIntegrand
      dsimp only
      rw [heq]
    exact ⟨((hErep φ).1.congr hae.symm), (integral_congr_ae hae).trans (hErep φ).2⟩
  have hsourceUniq : ∀ ν : Measure U, IsLocallyFiniteMeasure ν → ν.Regular →
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (P z).toReal)
          (fun z => G (z0+z)) φ.val z) = ∫ z : U, φ.val z.val ∂ν) → ν = Measure.map E μ := by
    intro ν hνloc hνreg hνrep
    apply hEuniq ν hνloc hνreg
    intro φ
    exact (hErep φ).2.trans ((hsourceRep φ).2.symm.trans (hνrep φ))
  have hgeneralUniq : ∀ ν : Measure U, IsLocallyFiniteMeasure ν → ν.Regular →
      (∀ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (fun z => (P z).toReal) H →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (P z).toReal) H φ.val z) =
            ∫ z : U, φ.val z.val ∂ν) → ν = Measure.map E μ) := by
    intro ν hνloc hνreg H hH hνrep
    have hlocal := (hraw.translate z0).hasLocalBochnerSobolev
    obtain ⟨_A,_hA,_hiA,_hAA,huniq⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hUopen (fun z => Pc (z0+z)) hlocal
    have hAG := (huniq (fun z => G (z0+z)) hEG.1 hEG.2).2
    have hH' := (hcoherent H).2 hH
    have hAH := (huniq H hH'.1 hH'.2).2
    apply hEuniq ν hνloc hνreg
    intro φ
    have hgradEq : (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => Pc (z0+z)) (fun z => G (z0+z)) φ.val z) =
        ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => Pc (z0+z)) H φ.val z :=
      (hAG φ φ.property.1 φ.property.2.1 φ.property.2.2).2.2.symm.trans
        (hAH φ φ.property.1 φ.property.2.1 φ.property.2.2).2.2
    have hpoint : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => Pc (z0+z)) H φ.val =ᵐ[volume.restrict U]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (P z).toReal) H φ.val := by
      filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
      have heq : Pc (z0+z) = (P z).toReal := by
        dsimp [Pc]
        rw [hP z hz]
      unfold PParabolic.Equation.LocalEnergy.Weak.weakIntegrand
      dsimp only
      rw [heq]
    exact hgradEq.trans ((integral_congr_ae hpoint).trans (hνrep φ))
  refine ⟨μ,hμloc,hμreg,hμzero,E,G,hVeq,hG,hrep,?_,hP,hsourceBound,hEloc,hEreg,hEG,hErep,hsourceG,hsourceRep,hEzero,hEuniq,hsourceUniq,hgeneralUniq⟩
  intro x
  have hh := hE x
  change (E x).val = -z0+x.val at hh
  have he : -z0 = ((center,0) : PParabolic.Space n × ℝ) := by simp [z0]
  simpa only [he] using hh

/-- Finite-box contact and no terminal atom on the original arbitrary ball. -/
theorem _root_.PParabolic.Capacity.Internal.LocalEnergy.Weak.box_contact_arbitrary_ball_parent {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp : ℝ) (hR : 0 < R) (hbs : b < s) (hsT : s < T) (hamp : 0 < amp)
    (center lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCube : ∀ i j, hi i - lo i = hi j - lo j)
    (hball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength (x-center) < R}) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
    let U : Set (PParabolic.Space n × ℝ) := (fun z => ((-center,0) : PParabolic.Space n × ℝ)+z) ⁻¹' PParabolic.Analysis.Comparison.continuationCylinder R b
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    let P : PParabolic.Space n × ℝ → EReal := PParabolic.Analysis.Comparison.lowerRegularization
      {z | PParabolic.spatialLength (z.1-center) < R ∧ b < z.2}
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p {z | PParabolic.spatialLength (z.1-center) < R ∧ b < z.2} ψ)
    U = {z | PParabolic.spatialLength (z.1-center) < R ∧ b < z.2} ∧
    (∀ z ∈ C ×ˢ Set.Ioc s T, P z = (amp : EReal)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (N : Set (PParabolic.Space n)) (δ : ℝ),
      IsOpen N ∧ C ⊆ N ∧ 0 < δ ∧
      (∀ x ∈ N, ∀ t ∈ Set.Ioo (T-δ) (T+δ),
        ((amp-ε : ℝ) : EReal) ≤ P (x,t) ∧ P (x,t) ≤ (amp : EReal))) ∧
    ∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (fun z => (P z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (P z).toReal) G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => (P z).toReal) G φ.val z) =
            ∫ z : U, φ.val z.val ∂μ) ∧
      μ (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) = 0 := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))
  let C' : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i-center i) (hi i-center i))
  let ψ' : PParabolic.Space n × ℝ → ℝ := (C' ×ˢ Set.Icc s T).indicator (fun _ => amp)
  let U : Set (PParabolic.Space n × ℝ) := (fun z => ((-center,0) : PParabolic.Space n × ℝ)+z) ⁻¹' PParabolic.Analysis.Comparison.continuationCylinder R b
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
  let P : PParabolic.Space n × ℝ → EReal := PParabolic.Analysis.Comparison.lowerRegularization
    {z | PParabolic.spatialLength (z.1-center) < R ∧ b < z.2}
    (PParabolic.Supersolutions.Comparison.pointwiseReduction p {z | PParabolic.spatialLength (z.1-center) < R ∧ b < z.2} ψ)
  let z0 : PParabolic.Space n × ℝ := (-center,0)
  obtain ⟨hmem,hinterior,hcube,hcenterball⟩ := PParabolic.Capacity.Internal.LocalEnergy.Weak.box_contact_recenter_cube_source R center lo hi hCInterior hCube hball
  obtain ⟨μ,hμloc,hμreg,hμzero,E,G,hVeq,hGc,hrepc,hE,hP,_hsourceBound,hEloc,hEreg,hEG,hErep,hsourceG,hsourceRep,hEzero,hEuniq,hsourceUniq,hgeneralUniq⟩ :=
    PParabolic.Capacity.Internal.LocalEnergy.Weak.box_contact_arbitrary_ball_riesz_transport hn p hp R b s T amp hR hbs hsT hamp center lo hi hCInterior hCube hball
  obtain ⟨dlo,dhi,_hD,_hmargin,_hcube,_hcompact,_hbounded,hDball,_B,_hB,htubes⟩ :=
    PParabolic.Capacity.Internal.Necessity.box_contact_step3_source_tube_with_shrinking_cutoffs hn p hp R b s T amp hR hbs hsT hamp
      (fun i => lo i-center i) (fun i => hi i-center i) hinterior hcube hcenterball
  have hpre := PParabolic.Capacity.Internal.Necessity.box_contact_preTop_contact_from_source_data hn p hp R b s T amp hR hbs hsT hamp
      (fun i => lo i-center i) (fun i => hi i-center i) hinterior hcenterball
  have hTube : ∀ ε : ℝ, 0 < ε → ∃ (N : Set (PParabolic.Space n)) (δ : ℝ),
      IsOpen N ∧ C ⊆ N ∧ 0 < δ ∧
      (∀ x ∈ N, ∀ t ∈ Set.Ioo (T-δ) (T+δ),
        ((amp-ε : ℝ) : EReal) ≤ P (x,t) ∧ P (x,t) ≤ (amp : EReal)) := by
    intro ε hε
    obtain ⟨N,δ,η,hN,hCN,hND,hδ,hbt,htop,htube,_hreal,_hη,_hηc,_hηsupp,_hηrange,_hηone,_hseq⟩ := htubes ε hε
    let N' : Set (PParabolic.Space n) := (fun x => -center+x) ⁻¹' N
    have hN' : IsOpen N' := hN.preimage (continuous_const.add continuous_id)
    have hCN' : C ⊆ N' := by
      intro x hx
      apply hCN
      apply (hmem (-center+x)).2
      have he : center+(-center+x)=x := by abel
      rw [he]
      exact hx
    refine ⟨N',δ,hN',hCN',hδ,?_⟩
    intro x hx t ht
    have hxN : -center+x ∈ N := hx
    have hxD : -center+x ∈ PParabolic.Analysis.Comparison.spatialBox dlo dhi := hND hxN
    have hxball : -center+x ∈ PParabolic.euclideanBall (n := n) R := hDball (subset_closure hxD)
    have hzU : (x,t) ∈ U := by
      change ((-center,0) : PParabolic.Space n × ℝ)+(x,t) ∈ PParabolic.Analysis.Comparison.continuationCylinder R b
      simpa only [Prod.mk_add_mk,zero_add] using
        (show (-center+x,t) ∈ PParabolic.Analysis.Comparison.continuationCylinder R b from ⟨hxball, by change b < t; linarith [ht.1]⟩)
    have hpSource : PParabolic.balayage p R b ψ' (-center+x,t) = P (x,t) := by
      simpa only [Prod.mk_add_mk,zero_add] using hP (x,t) hzU
    have hpTube := htube (-center+x) hxN t ht
    rw [← hpSource]
    exact hpTube
  have hContact : ∀ z ∈ C ×ˢ Set.Ioc s T, P z = (amp : EReal) := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    have hxC' : -center+x ∈ C' := by
      apply (hmem (-center+x)).2
      have he : center+(-center+x)=x := by abel
      rw [he]
      exact hx
    have hxball := hcenterball hxC'
    have hzU : (x,t) ∈ U := by
      change ((-center,0) : PParabolic.Space n × ℝ)+(x,t) ∈ PParabolic.Analysis.Comparison.continuationCylinder R b
      simpa only [Prod.mk_add_mk,zero_add] using
        (show (-center+x,t) ∈ PParabolic.Analysis.Comparison.continuationCylinder R b from ⟨hxball,by change b < t; linarith [ht.1]⟩)
    by_cases hlt : t < T
    · have hc := hpre (-center+x,t) ⟨hxC',ht.1,hlt⟩
      have he : PParabolic.balayage p R b ψ' (-center+x,t) = P (x,t) := by
        simpa only [Prod.mk_add_mk,zero_add] using hP (x,t) hzU
      exact he.symm.trans hc
    · have htT : t = T := le_antisymm ht.2 (le_of_not_gt hlt)
      subst t
      obtain ⟨N₁,δ₁,_hN₁,hCN₁,hδ₁,htube₁⟩ := hTube 1 (by norm_num)
      have hfinite := htube₁ x (hCN₁ hx) T ⟨by linarith,by linarith⟩
      have htop := ne_of_lt (lt_of_le_of_lt hfinite.2 (EReal.coe_lt_top amp))
      have hbot := (ne_of_lt (lt_of_lt_of_le (EReal.bot_lt_coe (amp-1)) hfinite.1)).symm
      have hcoe := EReal.coe_toReal htop hbot
      have hupper : (P (x,T)).toReal ≤ amp := by
        have hh := hfinite.2
        rw [← hcoe,EReal.coe_le_coe_iff] at hh
        exact hh
      have hlower : amp ≤ (P (x,T)).toReal := by
        apply le_of_forall_pos_le_add
        intro ε hε
        obtain ⟨N,δ,_hN,hCN,hδ,htube⟩ := hTube ε hε
        have hh := (htube x (hCN hx) T ⟨by linarith,by linarith⟩).1
        rw [← hcoe,EReal.coe_le_coe_iff] at hh
        linarith
      have heq : (P (x,T)).toReal = amp := le_antisymm hupper hlower
      rw [← hcoe,heq]
  refine ⟨hVeq,hContact,hTube,?_⟩
  refine ⟨Measure.map E μ,⟨hEloc,hEreg,⟨fun z => G (z0+z),hsourceG,hsourceRep⟩,hEzero⟩,?_⟩
  intro ν hν
  obtain ⟨hνloc,hνreg,⟨H,hH,hνrep⟩,_hνzero⟩ := hν
  exact hgeneralUniq ν hνloc hνreg H hH (fun φ => (hνrep φ).2)

end Wiener.LocalEnergy.Weak
end
