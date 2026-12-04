/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Capacity.API.ParabolicCapacity
public import PParabolic.Capacity.API.IntrinsicWienerMeasure
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Boundary.StationaryCylinder.IntrinsicData
public import PParabolic.Elliptic.Capacity.ComplementBall
public import PParabolic.GeneralReference.EllipticCapacity
public import PParabolic.GeneralReference.VariationalCapacity
import PParabolic.Capacity.Intrinsic.BallMass
import PParabolic.Capacity.Product.StationaryDatum
import PParabolic.Analysis.Cutoff.ClockInterval
import PParabolic.Analysis.Cutoff.SpatialDilation
import PParabolic.Capacity.HeightFiniteCapacityScaling
import PParabolic.Capacity.Product.TensorCompetitor
import PParabolic.Capacity.Product.TensorDual
import PParabolic.Elliptic.Capacity.SmoothTestEnergy
import PParabolic.GeneralReference.Capacity.EllipticCapacityLtTop
import PParabolic.GeneralReference.Capacity.ParabolicCapacityOfBall
import PParabolic.GeneralReference.Capacity.ExistsVariationalCapacityComparison
import PParabolic.GeneralReference.OfBall
import PParabolic.GeneralReference.ParabolicCapacity

/-! Product slab, stationary test, and admissible increment capacity upper bounds. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace PParabolic.Capacity.Internal

/-- At bottom zero, the literal
continuation variational capacity of a clock slab is bounded by one fixed
multiple of its duration and whole-space elliptic capacity. -/
theorem exists_variational_capacity_product_slab_le {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℝ) (hr : 0 < r) (H : Set (PParabolic.Space n))
        (hH : IsCompact H)
        (hHr : H ⊆ {x | PParabolic.spatialLength x ≤ r})
        (R : ℝ) (hR : 2 * r < R) (S : ℝ) (hS : 0 < S)
        (_hrs : r ^ p.val ≤ S) (D : PParabolic.GeneralReference.ReferenceDomain n)
        (hD : D.carrier = PParabolic.euclideanBall R),
        PParabolic.GeneralReference.variationalCapacity p hp D 0
          (H ×ˢ Set.Icc S (3 * S))
          (hH.prod isCompact_Icc)
          (by
            intro z hz
            rcases Set.mem_prod.mp hz with ⟨hx, ht⟩
            rw [PParabolic.GeneralReference.continuation, hD]
            change PParabolic.spatialLength z.1 < R ∧ 0 < z.2
            constructor
            · exact lt_of_le_of_lt (hHr hx) (by linarith)
            · exact lt_of_lt_of_le hS (Set.mem_Icc.mp ht).1) ≤
          ENNReal.ofReal (C * S) *
            PParabolic.GeneralReference.ellipticCapacity p hp Set.univ
              isOpen_univ H hH (Set.subset_univ H) := by
  obtain ⟨Ctensor, hCtensor, htensor⟩ := PParabolic.Capacity.Internal.exists_stationary_variational_tensor hn p hp hpn
  obtain ⟨Cdual, hCdual, hdual⟩ := PParabolic.Capacity.Internal.normalized_tensor_dual_cost_le hn p hp hpn
  let C : ℝ := Ctensor + Cdual
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro r hr H hH hHr R hR S hS _hrs D hD
  let K : Set (PParabolic.Space n × ℝ) := H ×ˢ Set.Icc S (3 * S)
  have hKcompact : IsCompact K := hH.prod isCompact_Icc
  have hKcont : K ⊆ PParabolic.GeneralReference.continuation D 0 := by
    intro z hz
    rcases Set.mem_prod.mp hz with ⟨hx, ht⟩
    rw [PParabolic.GeneralReference.continuation, hD]
    change PParabolic.spatialLength z.1 < R ∧ 0 < z.2
    constructor
    · exact lt_of_le_of_lt (hHr hx) (by linarith)
    · exact lt_of_lt_of_le hS (Set.mem_Icc.mp ht).1
  have hRpos : 0 < R := by linarith
  let F : Type := {f : PParabolic.Space n → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Set.univ ∧ ∀ x ∈ H, 1 ≤ f x}
  let E : F → ℝ≥0∞ := fun f =>
    ∫⁻ x, ENNReal.ofReal ‖PParabolic.FunctionSpaces.smoothSpatialGradient f.val x‖ ^
      p.val ∂volume
  have hCprod : 0 < C * S := mul_pos hC hS
  let c : ℝ≥0∞ := ENNReal.ofReal (C * S)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hCprod).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hscale : c * (⨅ f : F, E f) = ⨅ f : F, c * E f :=
    ENNReal.mul_iInf_of_ne hc0 hctop
  have hcapacity_eq :
      PParabolic.GeneralReference.ellipticCapacity p hp Set.univ isOpen_univ H hH
        (Set.subset_univ H) = ⨅ f : F, E f := by
    simp only [PParabolic.GeneralReference.ellipticCapacity]
    apply iInf_congr
    intro f
    simp [E]
  have hforall : ∀ f : F,
      PParabolic.GeneralReference.variationalCapacity p hp D 0 K hKcompact hKcont ≤
        c * E f := by
    intro f
    have hfenergy := PParabolic.GeneralReference.smooth_spatial_energy_lt_top_and_of_real_eq p f.val f.property.1
      f.property.2.1
    have hTensorResult := htensor r hr H hH hHr R hR S hS f
    obtain ⟨hVsm, hVcompact, hVsupport, hVnonneg, hVone,
      _, _, _, _, _, _, _, _, _, hηsupport, _, _, _, _, hSpatial⟩ := hTensorResult
    let v : PParabolic.Space n → ℝ :=
      PParabolic.Analysis.Internal.scaledBallCutoff (n := n) r * f.val
    let g : PParabolic.Space n → ℝ := fun x => Real.smoothTransition (2 * v x - 1)
    let η : ℝ → ℝ := PParabolic.Analysis.Internal.clockIntervalCutoff S
    let V : PParabolic.Space n × ℝ → ℝ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η
    have hVsupport' : tsupport V ⊆ PParabolic.euclideanBall R ×ˢ Set.univ := by
      simpa only [V, g, η] using hVsupport
    have hVtime : tsupport V ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
      change tsupport
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest g η) ⊆ _
      calc
        _ ⊆ tsupport g ×ˢ tsupport η :=
          PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest
        _ ⊆ Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
          apply Set.prod_mono (Set.subset_univ _)
          intro t ht
          have ht' := hηsupport ht
          exact lt_of_lt_of_le (by positivity : (0 : ℝ) < S / 2)
            (Set.mem_Icc.mp ht').1
    have hVsupportCont : tsupport V ⊆ D.carrier ×ˢ Set.Ioi (0 : ℝ) := by
      rw [hD]
      intro z hz
      change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Set.Ioi (0 : ℝ)
      exact ⟨(hVsupport' hz).1, (hVtime hz).2⟩
    let φ : {u : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
          tsupport u ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
          ∀ z ∈ PParabolic.GeneralReference.continuation D 0,
            K.indicator (fun _ => (1 : ℝ)) z ≤ u z} :=
      ⟨V, hVsm, hVcompact, (fun z hz =>
        Set.mem_prod.mpr ⟨(hVsupportCont hz).1, Set.mem_univ _⟩), by
        intro z hz
        by_cases hk : z ∈ K
        · simp [hk]
          rcases Set.mem_prod.mp hk with ⟨hx, ht⟩
          exact hVone z.1 hx z.2 ht
        · simp [hk]
          exact hVnonneg z⟩
    have hDualResult := hdual r hr H hH hHr R hR S hS _hrs f D hD
    have hDual := hDualResult.2
    have hcost :
        (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
          ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient V z‖ ^ p.val
              ∂volume) +
        (⨆ ψ : {u : PParabolic.Space n × ℝ → ℝ //
            ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
              tsupport u ⊆ PParabolic.GeneralReference.continuation D 0 ∧
              (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
                ENNReal.ofReal
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u z‖ ^ p.val
                  ∂volume) ≤ 1},
          ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D 0,
            V z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
            p.dual.val ≤
          ENNReal.ofReal (Ctensor * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val) +
            ENNReal.ofReal (Cdual * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val) := by
      apply add_le_add
      · simpa [PParabolic.GeneralReference.continuation, hD, V, g, η, v] using hSpatial
      · simpa [V, g, η, v] using hDual
    have hCostReal :
        Ctensor * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val +
          Cdual * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val =
        C * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
      dsimp [C]
      ring
    have hEnergyNonneg : 0 ≤ PParabolic.GeneralReference.smoothSpatialEnergy p f.val := hfenergy.2.1
    have hrealnonneg : 0 ≤ Ctensor * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
      positivity
    have hdualnonneg : 0 ≤ Cdual * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val := by
      positivity
    have hsumcost :
        ENNReal.ofReal (Ctensor * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val) +
          ENNReal.ofReal (Cdual * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val) =
        ENNReal.ofReal (C * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val) := by
      rw [← ENNReal.ofReal_add hrealnonneg hdualnonneg, hCostReal]
    have henergyENN :
        ENNReal.ofReal (PParabolic.GeneralReference.smoothSpatialEnergy p f.val) = E f := by
      simpa [E, PParabolic.GeneralReference.smoothSpatialEnergyENNReal] using hfenergy.2.2
    have hmul :
        ENNReal.ofReal (C * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val) = c * E f := by
      rw [show C * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val =
          (C * S) * PParabolic.GeneralReference.smoothSpatialEnergy p f.val by ring,
        ENNReal.ofReal_mul (mul_nonneg hC.le hS.le), henergyENN]
    calc
      PParabolic.GeneralReference.variationalCapacity p hp D 0 K hKcompact hKcont ≤
          (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z‖ ^ p.val
              ∂volume) +
          (⨆ ψ : {u : PParabolic.Space n × ℝ → ℝ //
              ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
                tsupport u ⊆ PParabolic.GeneralReference.continuation D 0 ∧
                (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
                  ENNReal.ofReal
                    ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u z‖ ^ p.val
                    ∂volume) ≤ 1},
            ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D 0,
              φ.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
              p.dual.val := by
        change (⨅ θ : {u : PParabolic.Space n × ℝ → ℝ //
            ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
              tsupport u ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
              ∀ z ∈ PParabolic.GeneralReference.continuation D 0,
                K.indicator (fun _ => (1 : ℝ)) z ≤ u z},
            (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
              ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient θ.val z‖ ^ p.val
                ∂volume) +
            (⨆ ψ : {u : PParabolic.Space n × ℝ → ℝ //
                ContDiff ℝ (∞ : ℕ∞ω) u ∧ HasCompactSupport u ∧
                  tsupport u ⊆ PParabolic.GeneralReference.continuation D 0 ∧
                  (∫⁻ z in PParabolic.GeneralReference.continuation D 0,
                    ENNReal.ofReal
                      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient u z‖ ^ p.val
                      ∂volume) ≤ 1},
              ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D 0,
                θ.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z|) ^
                p.dual.val) ≤ _
        exact iInf_le _ φ
      _ ≤ ENNReal.ofReal (Ctensor * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val) +
          ENNReal.ofReal (Cdual * S * PParabolic.GeneralReference.smoothSpatialEnergy p f.val) := hcost
      _ = c * E f := by rw [hsumcost, hmul]
  have hmain :
      PParabolic.GeneralReference.variationalCapacity p hp D 0 K hKcompact hKcont ≤
        c * (⨅ f : F, E f) := by
    rw [hscale]
    exact le_iInf hforall
  simpa [K, c, hcapacity_eq] using hmain

/-- 
The reverse product estimate on the intrinsic range, with one constant fixed
before the finite-ball datum and product slab are chosen. -/
theorem exists_parabolic_capacity_product_slab_le {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : PParabolic.CapacityDatum n) (r s : ℝ),
        0 < r → 0 < s → 2 * r < d.radius → d.bottom + 3 * s < d.top →
        r ^ p.val ≤ d.height ^ (p.val - 2) * s →
        ∀ (H : Set (PParabolic.Space n)) (hH : IsCompact H),
          H ⊆ {x | PParabolic.spatialLength x ≤ r} →
          d.compactSet = H ×ˢ Icc (d.bottom + s) (d.bottom + 3 * s) →
          PParabolic.parabolicCapacity hn p (Or.inr hp) d ≤
            ENNReal.ofReal (C * d.height ^ (p.val - 1) * s) *
              PParabolic.GeneralReference.ellipticCapacity p hp Set.univ
                isOpen_univ H hH (Set.subset_univ H) := by
  obtain ⟨Cu, hCu, hcomparison⟩ :=
    PParabolic.GeneralReference.exists_variationalCapacity_comparison hn p hp
  have hCuPos : 0 < Cu := lt_trans (by norm_num) hCu
  have hunit : ∀ (d : PParabolic.CapacityDatum n), d.height = 1 →
      PParabolic.parabolicCapacity hn p (Or.inr hp) d ≤
        ENNReal.ofReal Cu *
          PParabolic.GeneralReference.variationalCapacity p hp
            (PParabolic.GeneralReference.ofBall d).domain
            (PParabolic.GeneralReference.ofBall d).bottom
            (PParabolic.GeneralReference.ofBall d).compactSet
            (PParabolic.GeneralReference.ofBall d).isCompact
            (fun _ hz =>
              ⟨((PParabolic.GeneralReference.ofBall d).subset hz).1,
                ((PParabolic.GeneralReference.ofBall d).subset hz).2.1⟩) := by
    intro d hd
    let dBall := PParabolic.GeneralReference.ofBall d
    let V := PParabolic.GeneralReference.variationalCapacity p hp dBall.domain dBall.bottom
      dBall.compactSet dBall.isCompact
      (fun _ hz => ⟨(dBall.subset hz).1, (dBall.subset hz).2.1⟩)
    have hdBall : dBall.height = 1 := by
      simpa [dBall, PParabolic.GeneralReference.ofBall] using hd
    have h := (hcomparison dBall hdBall).2
    change PParabolic.parabolicCapacity hn p (Or.inr hp) d ≤ ENNReal.ofReal Cu * V
    rw [← PParabolic.GeneralReference.parabolicCapacity_ofBall hn p (Or.inr hp) d]
    exact h
  obtain ⟨Cv, hCv, hvariational⟩ := PParabolic.Capacity.Internal.exists_variational_capacity_product_slab_le hn p hp hpn
  refine ⟨Cu * Cv, mul_pos hCuPos hCv, ?_⟩
  intro d r s hr hs h2r hbc hrs H hH hHr hcompact
  let S : ℝ := d.height ^ (p.val - 2) * s
  have hS : 0 < S := by
    dsimp [S]
    exact mul_pos (Real.rpow_pos_of_pos d.height_pos _) hs
  have hcompactTransport := PParabolic.Capacity.Sufficiency.exists_unit_height_product_slab hn p hp d H s hs hbc hcompact
  dsimp only at hcompactTransport
  obtain ⟨d₁, hrad, hbottom, _htop, hheight, hcompact₁, hcapacity⟩ :=
    hcompactTransport
  have hcompact₁' : d₁.compactSet = H ×ˢ Icc S (3 * S) := by
    simpa [S] using hcompact₁
  let dBall := PParabolic.GeneralReference.ofBall d₁
  let V := PParabolic.GeneralReference.variationalCapacity p hp dBall.domain
    dBall.bottom dBall.compactSet dBall.isCompact
    (fun _ hz => ⟨(dBall.subset hz).1, (dBall.subset hz).2.1⟩)
  have hDcarrier : dBall.domain.carrier = PParabolic.euclideanBall d.radius := by
    simp [dBall, PParabolic.GeneralReference.ofBall, hrad]
  have hvariational := hvariational r hr H hH hHr d.radius h2r S hS hrs
    dBall.domain hDcarrier
  have hunit₁ :
      PParabolic.parabolicCapacity hn p (Or.inr hp) d₁ ≤ ENNReal.ofReal Cu * V := by
    simpa [V] using hunit d₁ hheight
  have hvar₁ : V ≤ ENNReal.ofReal (Cv * S) *
      PParabolic.GeneralReference.ellipticCapacity p hp Set.univ
        isOpen_univ H hH (Set.subset_univ H) := by
    simpa [V, dBall, PParabolic.GeneralReference.ofBall, hbottom, hcompact₁'] using
      hvariational
  have hcoefReal :
      d.height * (Cu * (Cv * S)) = (Cu * Cv) * d.height ^ (p.val - 1) * s := by
    dsimp [S]
    rw [show p.val - 1 = (p.val - 2) + 1 by ring,
      Real.rpow_add d.height_pos, Real.rpow_one]
    ring
  have hcoef :
      ENNReal.ofReal d.height *
          (ENNReal.ofReal Cu * ENNReal.ofReal (Cv * S)) =
        ENNReal.ofReal ((Cu * Cv) * d.height ^ (p.val - 1) * s) := by
    rw [← ENNReal.ofReal_mul hCuPos.le, ← ENNReal.ofReal_mul d.height_pos.le,
      hcoefReal]
  calc
    PParabolic.parabolicCapacity hn p (Or.inr hp) d =
        ENNReal.ofReal d.height *
          PParabolic.parabolicCapacity hn p (Or.inr hp) d₁ := hcapacity
    _ ≤ ENNReal.ofReal d.height * (ENNReal.ofReal Cu * V) :=
      by gcongr
    _ ≤ ENNReal.ofReal d.height *
          (ENNReal.ofReal Cu *
            (ENNReal.ofReal (Cv * S) *
              PParabolic.GeneralReference.ellipticCapacity p hp Set.univ
                isOpen_univ H hH (Set.subset_univ H))) := by
      gcongr
    _ = ENNReal.ofReal ((Cu * Cv) * d.height ^ (p.val - 1) * s) *
          PParabolic.GeneralReference.ellipticCapacity p hp Set.univ
            isOpen_univ H hH (Set.subset_univ H) := by
      rw [show ENNReal.ofReal d.height *
          (ENNReal.ofReal Cu *
            (ENNReal.ofReal (Cv * S) *
              PParabolic.GeneralReference.ellipticCapacity p hp Set.univ
                isOpen_univ H hH (Set.subset_univ H))) =
          (ENNReal.ofReal d.height *
            (ENNReal.ofReal Cu * ENNReal.ofReal (Cv * S))) *
            PParabolic.GeneralReference.ellipticCapacity p hp Set.univ
              isOpen_univ H hH (Set.subset_univ H) by ac_rfl]
      rw [hcoef]
    _ = ENNReal.ofReal (Cu * Cv * d.height ^ (p.val - 1) * s) *
          PParabolic.GeneralReference.ellipticCapacity p hp Set.univ
            isOpen_univ H hH (Set.subset_univ H) := by ring_nf

/-- One constant chosen before the
stationary frame controls every admissible test mass by the elliptic capacity
of its spatial complement ball. -/
theorem exists_stationary_intrinsic_test_capacity_le {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L Cstar : ℝ) (hL : 4 < L) (hCstar : 0 < Cstar)
        (D : Set (PParabolic.Space n)) (hD : IsOpen D)
        (hDb : Bornology.IsBounded D)
        (h0 : (0 : PParabolic.Space n) ∈ frontier D)
        (a : ℝ) (ha : 0 < a) (j : ℕ) (_hj : 3 ≤ j)
        (q : ℝ) (hq : 0 < q) (_hqa : q ≤ a),
        PParabolic.Capacity.Sufficiency.capc_a hn p (Or.inr hp)
            (PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hCstar
              D hD hDb h0) a ha j q hq ≤
          C * a ^ (p.val - 1) * PParabolic.intrinsicTime j *
            (PParabolic.GeneralReference.ellipticCapacity p hp Set.univ isOpen_univ
              (PParabolic.Elliptic.closedComplementBall D (PParabolic.intrinsicRadius p j q hq))
              (PParabolic.Elliptic.closed_complement_ball_properties D hD (PParabolic.intrinsicRadius p j q hq)
                (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity
                  p j q hq).2.1).1
              (Set.subset_univ _)).toReal := by
  obtain ⟨C, hC, hProduct⟩ := exists_parabolic_capacity_product_slab_le hn p hp hpn
  refine ⟨C, hC, ?_⟩
  intro L Cstar hL hCstar D hD hDb h0 a ha j _hj q hq _hqa
  let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hCstar D hD hDb h0
  let r := PParabolic.intrinsicRadius p j q hq
  let s := PParabolic.intrinsicTime j
  let H := PParabolic.Elliptic.closedComplementBall D r
  let d := PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha j q hq
  let c := PParabolic.Capacity.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq
  let E := PParabolic.GeneralReference.ellipticCapacity p hp Set.univ isOpen_univ H
    (PParabolic.Elliptic.closed_complement_ball_properties D hD r
      (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1).1
    (Set.subset_univ H)
  have hslab := PParabolic.Capacity.Sufficiency.stationary_intrinsic_capacity_datum_spec p hp L Cstar hL hCstar D hD hDb h0 a ha j _hj q hq
  dsimp only [T, r, s, H, d] at hslab
  rcases hslab with
    ⟨hcompactSet, hdRadius, hdBottom, hdTop, hr, hs, _hleft, _hright,
      _hslabTime, hHcompact, _hHreference, h2r, _hcompactSubset⟩
  have hHclosed := (PParabolic.Elliptic.closed_complement_ball_properties D hD r hr).2.1
  have hclockData := PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity
    p j q hq
  have hclock : q ^ (2 - p.val) * r ^ p.val = s := by
    simpa only [r, s] using hclockData.2.2
  have hcancel : q ^ (p.val - 2) * q ^ (2 - p.val) = 1 := by
    rw [← Real.rpow_add hq, show (p.val - 2) + (2 - p.val) = 0 by ring,
      Real.rpow_zero]
  have hrpow : r ^ p.val = q ^ (p.val - 2) * s := by
    calc
      r ^ p.val = (q ^ (p.val - 2) * q ^ (2 - p.val)) * r ^ p.val := by
        rw [hcancel]
        ring
      _ = q ^ (p.val - 2) * (q ^ (2 - p.val) * r ^ p.val) := by ring
      _ = q ^ (p.val - 2) * s := by rw [hclock]
  have hexp : 0 ≤ p.val - 2 := by linarith
  have hqpow : q ^ (p.val - 2) ≤ a ^ (p.val - 2) :=
    Real.rpow_le_rpow hq.le _hqa hexp
  have hscale : r ^ p.val ≤ a ^ (p.val - 2) * s := by
    rw [hrpow]
    exact mul_le_mul_of_nonneg_right hqpow hs.le
  have hbc : d.bottom + 3 * s < d.top := by
    rw [hdBottom, hdTop]
    linarith [hs]
  have hcompactProduct : d.compactSet = H ×ˢ Set.Icc (d.bottom + s) (d.bottom + 3 * s) := by
    have hbottomStart : d.bottom + s = -4 * s := by rw [hdBottom]; ring
    have hbottomEnd : d.bottom + 3 * s = -2 * s := by rw [hdBottom]; ring
    rw [hcompactSet, ← hbottomStart, ← hbottomEnd]
  have hProductBound := hProduct d r s hr hs h2r hbc hscale H hHcompact hHclosed
    hcompactProduct
  have hEllipticFinite : E < ⊤ := by
    dsimp [E]
    exact PParabolic.GeneralReference.ellipticCapacity_lt_top p hp Set.univ isOpen_univ
      H (PParabolic.Elliptic.closed_complement_ball_properties D hD r hr).1 (Set.subset_univ H)
  have hcapENN : PParabolic.parabolicCapacity hn p (Or.inr hp) d = ENNReal.ofReal c := by
    have hmass := PParabolic.Capacity.Sufficiency.intrinsic_capacity_eq_ball_and_counted_mass hn p hp T a q ha hq j
    dsimp only at hmass
    simpa only [c, d] using hmass.2.2.2.2
  have hcapNonneg : 0 ≤ c := by
    have hmass := PParabolic.Capacity.Sufficiency.intrinsic_capacity_eq_ball_and_counted_mass hn p hp T a q ha hq j
    dsimp only at hmass
    simpa only [c] using hmass.2.2.1
  have hdheight : d.height = a := by rfl
  have hcoefNonneg : 0 ≤ C * d.height ^ (p.val - 1) * s := by
    rw [hdheight]
    exact mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg ha.le _)) hs.le
  have hproductFinite :
      ENNReal.ofReal (C * d.height ^ (p.val - 1) * s) * E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEllipticFinite.ne
  have hreal := ENNReal.toReal_mono hproductFinite hProductBound
  rw [hcapENN, ENNReal.toReal_ofReal hcapNonneg] at hreal
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoefNonneg] at hreal
  simpa only [hdheight, c, E, s, H, r] using hreal

end PParabolic.Capacity.Internal

namespace PParabolic.GeneralReference

/-- The fixed stationary capacity
upper bound controls every genuinely admissible increment by the normalized
elliptic capacity of its spatial complement ball. -/
theorem admissibleIncrement_lt_normalized_ellipticCapacity {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L Cstar : ℝ) (hL : 4 < L) (hCstar : 0 < Cstar)
        (D : Set (PParabolic.Space n)) (hD : IsOpen D)
        (hDb : Bornology.IsBounded D)
        (h0 : (0 : PParabolic.Space n) ∈ frontier D)
        (a : ℝ) (ha : 0 < a) (j : ℕ) (_hj : 3 ≤ j)
        (q : ℝ) (hq : 0 < q),
        q ∈ PParabolic.Capacity.Sufficiency.intrinsicAdmissibleSet hn p
          (Or.inr hp)
          (PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hCstar
            D hD hDb h0) a ha j →
        q < a * (C / Cstar) ^ (1 / (p.val - 1)) *
          ((PParabolic.GeneralReference.ellipticCapacity p hp Set.univ isOpen_univ
              (PParabolic.Elliptic.closedComplementBall D (PParabolic.intrinsicRadius p j q hq))
              (PParabolic.Elliptic.closed_complement_ball_properties D hD (PParabolic.intrinsicRadius p j q hq)
                (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity
                  p j q hq).2.1).1
              (Set.subset_univ
                (PParabolic.Elliptic.closedComplementBall D (PParabolic.intrinsicRadius p j q hq)))).toReal /
            PParabolic.intrinsicRadius p j q hq ^ ((n : ℝ) - p.val)) ^
              (1 / (p.val - 1)) := by
  obtain ⟨C, hC, hStationary⟩ :=
    PParabolic.Capacity.Internal.exists_stationary_intrinsic_test_capacity_le hn p hp hpn
  refine ⟨C, hC, ?_⟩
  intro L Cstar hL hCstar D hD hDb h0 a ha j _hj q hq hadm
  let T := PParabolic.stationaryCylinderIntrinsicData p hp L Cstar hL hCstar
    D hD hDb h0
  let r := PParabolic.intrinsicRadius p j q hq
  let s := PParabolic.intrinsicTime j
  let H := PParabolic.Elliptic.closedComplementBall D r
  let cap := PParabolic.GeneralReference.ellipticCapacity p hp Set.univ isOpen_univ
    H (PParabolic.Elliptic.closed_complement_ball_properties D hD r
      (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1).1
    (Set.subset_univ H)
  let c := PParabolic.Capacity.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq
  change 1 ≤ j ∧ ∃ hq' : 0 < q, q ≤ a ∧
    PParabolic.Capacity.Sufficiency.capc_a hn p (Or.inr hp) T a ha j q hq' >
      T.threshold * q * (PParabolic.intrinsicRadius p j q hq') ^ n at hadm
  rcases hadm with ⟨_, hq', hqa, hadm_cap⟩
  have hUpper := hStationary L Cstar hL hCstar D hD hDb h0 a ha j _hj q hq hqa
  have hupper : c ≤ C * a ^ (p.val - 1) * s * cap.toReal := by
    simpa only [c, s, cap, H, r, T] using hUpper
  have hstrict : Cstar * q * r ^ n < c := by
    exact hadm_cap
  have hr : 0 < r :=
    (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
  have hs : 0 < s :=
    (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
  have hclock : q ^ (2 - p.val) * r ^ p.val = s := by
    simpa only [r, s] using
      (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.2
  have hqpow : q ^ (p.val - 1) * q ^ (2 - p.val) = q := by
    rw [← Real.rpow_add hq, show (p.val - 1) + (2 - p.val) = 1 by ring,
      Real.rpow_one]
  have hrpow : r ^ ((n : ℝ) - p.val) * r ^ p.val = r ^ n := by
    rw [← Real.rpow_add hr, show ((n : ℝ) - p.val) + p.val = (n : ℝ) by ring,
      Real.rpow_natCast]
  have hfactor : q * r ^ n = q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) * s := by
    calc
      q * r ^ n =
          (q ^ (p.val - 1) * q ^ (2 - p.val)) *
            (r ^ ((n : ℝ) - p.val) * r ^ p.val) := by rw [hqpow, hrpow]
      _ = q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) *
            (q ^ (2 - p.val) * r ^ p.val) := by ring
      _ = q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) * s := by rw [hclock]
  have hscaled :
      Cstar * q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) * s <
        C * a ^ (p.val - 1) * s * cap.toReal := by
    calc
      Cstar * q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) * s =
          Cstar * q * r ^ n := by
            calc
              _ = Cstar * (q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) * s) := by ring
              _ = Cstar * (q * r ^ n) := by rw [← hfactor]
              _ = Cstar * q * r ^ n := by ring
      _ < c := hstrict
      _ ≤ C * a ^ (p.val - 1) * s * cap.toReal := hupper
  have hscaled' :
      (Cstar * q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val)) * s <
        (C * a ^ (p.val - 1) * cap.toReal) * s := by
    calc
      _ = Cstar * q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) * s := by ring
      _ < C * a ^ (p.val - 1) * s * cap.toReal := hscaled
      _ = (C * a ^ (p.val - 1) * cap.toReal) * s := by ring
  have hcancelled :
      Cstar * q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) <
        C * a ^ (p.val - 1) * cap.toReal := by
    apply (mul_lt_mul_iff_right₀ hs).mp
    simpa only [mul_comm] using hscaled'
  have hrden : 0 < r ^ ((n : ℝ) - p.val) := Real.rpow_pos_of_pos hr _
  have hnormalized :
      q ^ (p.val - 1) <
        (C / Cstar) * a ^ (p.val - 1) *
          (cap.toReal / r ^ ((n : ℝ) - p.val)) := by
    have hdiv₁ :
        q ^ (p.val - 1) * r ^ ((n : ℝ) - p.val) <
          (C * a ^ (p.val - 1) * cap.toReal) / Cstar := by
      apply (lt_div_iff₀ hCstar).2
      simpa [mul_assoc, mul_left_comm, mul_comm] using hcancelled
    have hdiv₂ :
        q ^ (p.val - 1) <
          ((C * a ^ (p.val - 1) * cap.toReal) / Cstar) /
            r ^ ((n : ℝ) - p.val) :=
      (lt_div_iff₀ hrden).2 (by simpa using hdiv₁)
    have hrewrite :
        ((C * a ^ (p.val - 1) * cap.toReal) / Cstar) /
            r ^ ((n : ℝ) - p.val) =
          (C / Cstar) * a ^ (p.val - 1) *
            (cap.toReal / r ^ ((n : ℝ) - p.val)) := by
      field_simp [ne_of_gt hCstar, ne_of_gt hrden]
    rw [hrewrite] at hdiv₂
    exact hdiv₂
  have halpha : 0 < p.val - 1 := by linarith
  have hbeta : 0 < 1 / (p.val - 1) := by positivity
  have hcoef : 0 < C / Cstar := div_pos hC hCstar
  have hfirst : 0 < (C / Cstar) * a ^ (p.val - 1) :=
    mul_pos hcoef (Real.rpow_pos_of_pos ha _)
  have hcapratio :
      0 < cap.toReal / r ^ ((n : ℝ) - p.val) := by
    by_contra hnot
    have hnonpos : cap.toReal / r ^ ((n : ℝ) - p.val) ≤ 0 := le_of_not_gt hnot
    have hnonposProduct := mul_nonpos_of_nonneg_of_nonpos hfirst.le hnonpos
    have hpositive : 0 < (C / Cstar) * a ^ (p.val - 1) *
        (cap.toReal / r ^ ((n : ℝ) - p.val)) :=
      lt_trans (Real.rpow_pos_of_pos hq _) hnormalized
    linarith
  have hpowered := Real.rpow_lt_rpow
    (Real.rpow_nonneg hq.le _) hnormalized hbeta
  have hexponent : (p.val - 1) * (1 / (p.val - 1)) = 1 := by
    field_simp [ne_of_gt halpha]
  have hleft : (q ^ (p.val - 1)) ^ (1 / (p.val - 1)) = q := by
    rw [← Real.rpow_mul hq.le, hexponent, Real.rpow_one]
  have hright :
      ((C / Cstar) * a ^ (p.val - 1) *
        (cap.toReal / r ^ ((n : ℝ) - p.val))) ^ (1 / (p.val - 1)) =
      (C / Cstar) ^ (1 / (p.val - 1)) * a *
        (cap.toReal / r ^ ((n : ℝ) - p.val)) ^ (1 / (p.val - 1)) := by
    calc
      _ = ((C / Cstar) * a ^ (p.val - 1)) ^ (1 / (p.val - 1)) *
            (cap.toReal / r ^ ((n : ℝ) - p.val)) ^ (1 / (p.val - 1)) := by
        exact Real.mul_rpow
          (mul_nonneg hcoef.le (Real.rpow_nonneg ha.le _)) hcapratio.le
      _ = (C / Cstar) ^ (1 / (p.val - 1)) *
            (a ^ (p.val - 1)) ^ (1 / (p.val - 1)) *
            (cap.toReal / r ^ ((n : ℝ) - p.val)) ^ (1 / (p.val - 1)) := by
        rw [Real.mul_rpow hcoef.le (Real.rpow_nonneg ha.le _)]
      _ = (C / Cstar) ^ (1 / (p.val - 1)) * a *
            (cap.toReal / r ^ ((n : ℝ) - p.val)) ^ (1 / (p.val - 1)) := by
        rw [← Real.rpow_mul ha.le, hexponent, Real.rpow_one]
  calc
    q < (C / Cstar) ^ (1 / (p.val - 1)) * a *
        (cap.toReal / r ^ ((n : ℝ) - p.val)) ^ (1 / (p.val - 1)) := by
      simpa only [hleft, hright] using hpowered
    _ = a * (C / Cstar) ^ (1 / (p.val - 1)) *
        (cap.toReal / r ^ ((n : ℝ) - p.val)) ^ (1 / (p.val - 1)) := by ring

end PParabolic.GeneralReference
