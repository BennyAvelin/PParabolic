/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.Regularity.Singular.Lower.BallBoundary
public import PParabolic.Analysis.Geometry.EuclideanBall

public import PParabolic.Regularity.Upper.Energy.JointEquation

public import PParabolic.Existence.Reaction.JointEnergyIdentity
public import PParabolic.Equation.Weak.Basic.Integrability
public import PParabolic.Equation.Operator.Euler.FluxPairing

public import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandEnergyLimit
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
public import PParabolic.Analysis.SmoothCompactCutoff
public import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.Evolution
open scoped Topology ENNReal NNReal
namespace Wiener.Evolution


theorem _root_.PParabolic.Regularity.Internal.Evolution.exists_penalty_energy_solution
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T)
    (a : ℝ) (ha : 0 ≤ a) (N : ℕ) (hN : 1 ≤ N)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψsmooth : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψcompact : HasCompactSupport ψ)
    (hψsupport : tsupport ψ ⊆ (PParabolic.euclideanBall R) ×ˢ Ioo b T)
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) :
    let D := PParabolic.euclideanBall (n := n) R
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) R
    let g := fun (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b T) (s : ℝ) => (N : ℝ) * max (ψ (x,t.val)-s) 0
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath D b T, ∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ, ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n,
      u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 ∧ PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d ∧
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb u z U G ∧ PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p g u U G ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x ∧ u t x ≤ a) ∧
      (∀ φ : PParabolic.Space n × ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo b T →
        let dt := fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => fderiv ℝ φ (y.1,y.2.val) (0,1)
        let dx := fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.HilbertVec.ofVec
          (fun i => fderiv ℝ φ (y.1,y.2.val) (Pi.single i 1,0))
        Integrable (fun y => -U y * dt y + inner ℝ (PParabolic.Equation.pFlux p (G y)) (dx y)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        Integrable (fun y => (N : ℝ) * max (ψ (y.1,y.2.val)-U y) 0 * φ (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
        (∫ y, -U y * dt y + inner ℝ (PParabolic.Equation.pFlux p (G y)) (dx y) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
          ∫ y, (N : ℝ) * max (ψ (y.1,y.2.val)-U y) 0 * φ (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  have _hN := hN
  have _hc := hψcompact
  have _hs := hψsupport
  dsimp only
  let D := PParabolic.euclideanBall (n := n) R
  let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) R
  let gc : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ := fun x t s =>
    (N:ℝ)*max (ψ (x,t.val)-max s 0) 0
  let g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ := fun x t s =>
    (N:ℝ)*max (ψ (x,t.val)-s) 0
  have hNm : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hψmeas : NullMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ψ (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (hψsmooth.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).measurable.nullMeasurable
  have hgc : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T ((N:ℝ)*a) gc := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro s
      exact (continuous_const.mul (((hψsmooth.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).sub continuous_const).max
        continuous_const)).measurable.nullMeasurable
    · filter_upwards with y
      exact continuous_const.mul ((continuous_const.sub (continuous_id.max continuous_const)).max continuous_const)
    · filter_upwards with y
      constructor
      · intro s
        rw [abs_of_nonneg (mul_nonneg hNm (le_max_right _ _))]
        apply mul_le_mul_of_nonneg_left _ hNm
        exact max_le (by linarith only [(hψbound (y.1,y.2.val)).2, le_max_right s 0]) ha
      · intro s r hsr
        apply mul_le_mul_of_nonneg_left _ hNm
        exact max_le_max (sub_le_sub_left (max_le_max hsr le_rfl) _) le_rfl
  obtain ⟨u, hsol, ⟨z,d,U,G,hw,hr,he,hclip⟩, _⟩ :=
    PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p hp D ho hb
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
      b T hbt ((N:ℝ)*a) gc hgc 0
  have hbounds := hclip (0 : PParabolic.Space n) R a (N:ℝ) (fun x t => ψ (x,t.val)) hR
    (by ext x; simp only [D, PParabolic.euclideanBall, sub_zero, mem_ofPred_eq]) rfl hψmeas
    (Eventually.of_forall fun y => hψbound (y.1,y.2.val))
    (Eventually.of_forall fun _ _ => rfl)
  obtain ⟨U,G,hr,hUlp,hGlp,he⟩ := hw.exists_joint_energy_representatives hp hbt hgc
  have hUbound := (hsol.clipped_bounds hp hbt hgc rfl hr (a := a) (N := (N:ℝ))
    (ψ := fun x t => ψ (x,t.val))
    (Eventually.of_forall fun y => hψbound (y.1,y.2.val))
    (Eventually.of_forall fun _ _ => rfl)).1
  have hpath (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      gc x t (u.interior t x) = g x t (u.interior t x) := by
    filter_upwards [hbounds.2 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
    dsimp only [gc,g]
    change 0 ≤ u.interior t x ∧ u.interior t x ≤ a at hx
    rw [max_eq_left hx.1]
  have hw' : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp g u z d := by
    refine ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,?_⟩
    filter_upwards [hw.2.2.2.2] with t ht
    intro v
    rw [ht v]
    apply integral_congr_ae
    exact (hpath t).mono fun x hx => congrArg (fun r => r * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x) hx
  have he' : PParabolic.FunctionSpaces.Evolution.HasEnergyIdentity p g u U G := by
    have hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        gc x t (U (x,t)) = g x t (U (x,t)) := by
      filter_upwards [hr.2.2] with t ht
      filter_upwards [ht.1, hpath t] with x hx heq
      rw [hx]
      exact heq
    intro s t hst
    have hei := he s t hst
    have heq : (∫ τ, ∫ x, gc x τ (U (x,τ))*U (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
        ∫ τ, ∫ x, g x τ (U (x,τ))*U (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hrep] with τ hτ
      apply integral_congr_ae
      exact hτ.mono fun x hx => congrArg (fun r => r*U (x,τ)) hx
    rw [heq] at hei
    exact hei
  refine ⟨u,z,d,U,G,hsol.1,hw',hr,he',hbounds.2,?_⟩
  intro φ hφ hc hs
  have _hs := hs
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hdt : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => fderiv ℝ φ (y.1,y.2.val) (0,1)) 2
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
        (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hφ hc 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
  have hdx : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.HilbertVec.ofVec
      (fun i => fderiv ℝ φ (y.1,y.2.val) (Pi.single i 1,0))) p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
        (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hφ hc p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
  have hφlp : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => φ (y.1,y.2.val)) 2
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
        (hφ.continuous.memLp_of_hasCompactSupport hc)
  have hrxn : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (N:ℝ)*max (ψ (y.1,y.2.val)-U y) 0) 2
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply MemLp.of_bound
      (((continuous_id.max continuous_const).comp_aestronglyMeasurable
        ((hψsmooth.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable.sub hr.1)).const_mul (N:ℝ)) ((N:ℝ)*a)
    filter_upwards [hUbound] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hNm (le_max_right _ _))]
    apply mul_le_mul_of_nonneg_left _ hNm
    apply max_le _ ha
    change ψ (y.1,y.2.val)-U y ≤ a
    exact sub_le_iff_le_add.mpr ((hψbound (y.1,y.2.val)).2.trans (le_add_of_nonneg_right hy.1))
  have hFint := (hUlp.neg.integrable_mul hdt).add (PParabolic.Equation.Internal.integrable_pFlux_inner p hGlp hdx)
  have hRint := hrxn.integrable_mul hφlp
  refine ⟨hFint,hRint,?_⟩
  let φ₀ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) := ⟨φ,hφ,hc,hs⟩
  obtain ⟨χ,hχ,hχc,hχs,hχ01,hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hc (ho.prod isOpen_Ioo) hs
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hφ.continuous
  let A := max M 0
  let ζ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
    ⟨A • χ,hχ.const_smul A,hχc.smul_left,(tsupport_smul_subset_right (fun _ => A) χ).trans hχs⟩
  have hζ (y : PParabolic.Space n × ℝ) : 0 ≤ (ζ : PParabolic.Space n × ℝ → ℝ) y :=
    mul_nonneg (le_max_right _ _) (hχ01 y).1
  have hplus (y : PParabolic.Space n × ℝ) : 0 ≤ ((φ₀+ζ : PParabolic.Analysis.smoothTestSubmodule _) : PParabolic.Space n × ℝ → ℝ) y := by
    change 0 ≤ φ y+A*χ y
    by_cases hy : y ∈ tsupport φ
    · rw [subset_of_mem_nhdsSet hχ1 hy,mul_one]
      have hbφ := hM y
      rw [Real.norm_eq_abs] at hbφ
      have hlow := neg_abs_le (φ y)
      have hMA : M ≤ A := le_max_left _ _
      linarith only [hbφ,hlow,hMA]
    · rw [image_eq_zero_of_notMem_tsupport hy,zero_add]
      exact hζ y
  obtain ⟨w₁,hw₁,hg₁,hi₁⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.fullEnergy_nonnegative_joint_identity
    hp hbt u (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d
      (hw.toFullEnergyWitness hp) (φ₀+ζ) hplus
  obtain ⟨w₂,hw₂,hg₂,hi₂⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.fullEnergy_nonnegative_joint_identity
    hp hbt u (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d
      (hw.toFullEnergyWitness hp) ζ hζ
  let w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => w₁ t-w₂ t
  have hwm : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hw₁.sub hw₂
  have hspace (y : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (φ₀+ζ) y =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ₀ y+PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ y := by
    apply PiLp.ext
    intro i
    change fderiv ℝ (φ+(ζ : PParabolic.Space n × ℝ → ℝ)) y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = _
    rw [fderiv_add (hφ.differentiable (by simp) y) (ζ.property.1.differentiable (by simp) y)]
    rfl
  have htime (y : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ₀+ζ) y =
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ₀ y+PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ y := by
    change fderiv ℝ (φ+(ζ : PParabolic.Space n × ℝ → ℝ)) y (0,1) = _
    rw [fderiv_add (hφ.differentiable (by simp) y) (ζ.property.1.differentiable (by simp) y)]
    rfl
  have hwgrad (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t.val) := by
    filter_upwards [hg₁ t,hg₂ t,Lp.coeFn_sub (w₁ t).gradientLp (w₂ t).gradientLp] with x hx hy hz
    change ((w₁ t).gradientLp-(w₂ t).gradientLp) x = _
    rw [hz,Pi.sub_apply,hx,hy,hspace]
    exact add_sub_cancel_right _ _
  have hwvalue (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => φ (x,t.val) := by
    let φt : PParabolic.Space n → ℝ := fun x => φ (x,t.val)
    have hφt : ContDiff ℝ (⊤ : ℕ∞) φt := hφ.comp (contDiff_id.prodMk contDiff_const)
    have hct : HasCompactSupport φt := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section hc t.val
    have hst : tsupport φt ⊆ D := fun x hx => (hs
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset φ t.val hx)).1
    let v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth φt hφt hct hst
    have hgv : ((v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t.val) := by
      have he := (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hφt hct).coeFn_toLp
      filter_upwards [he] with x hx
      change ((PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hφt hct).toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φt)) x = _
      rw [hx]
      exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.spatialGradient_joint_section hφ t.val x
    have hwv : w t = v := PParabolic.FunctionSpaces.DirichletSpace.gradientLp_injective (Lp.ext ((hwgrad t).trans hgv.symm))
    rw [hwv]
    have h2 : MemLp φt 2 (PParabolic.FunctionSpaces.spatialMeasure D) := (hφt.continuous.memLp_of_hasCompactSupport hct).restrict D
    have hv := PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap_ofSupportedSmooth (hn := hn) (ho := ho) (hb := hb) hp φt hφt hct hst h2
    change (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp v : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φt
    rw [show PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp v = h2.toLp φt from hv]
    exact h2.coeFn_toLp
  have hsectionInt (η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      Integrable (fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (x,t.val)*u.interior t x) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have htcont : Continuous (fun x : PParabolic.Space n => fderiv ℝ (η : PParabolic.Space n × ℝ → ℝ) (x,t.val) (0,1)) :=
      ((η.property.1.continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_id.prodMk continuous_const)
    have htcompact := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
      (η.property.2.1.fderiv_apply ℝ (0,1)) t.val
    have htm : MemLp (fun x : PParabolic.Space n => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (x,t.val)) 2
        (PParabolic.FunctionSpaces.spatialMeasure D) := (htcont.memLp_of_hasCompactSupport htcompact).restrict D
    exact htm.integrable_mul (Lp.memLp (u.interior t))
  have htimeInt (η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) :
      Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (x,t.val)*
        u.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    have hm : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (y.1,y.2.val)) 2
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
          (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative η.property.1 η.property.2.1 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    have hi := hm.integrable_mul hUlp
    apply hi.integral_prod_right.congr
    filter_upwards [hr.2.2] with t ht
    apply integral_congr_ae
    exact ht.1.mono fun x hx => congrArg (fun r => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η (x,t.val)*r) hx
  have hd₁ := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hw.2.1 hw₁
  have hd₂ := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hw.2.1 hw₂
  have hdw := PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hw.2.1 hwm
  have hid : (∫ t, d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t.val)*u.interior t x
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by
    have hdsub : (fun t => d t (w t)) = fun t => d t (w₁ t)-d t (w₂ t) := by
      funext t
      exact map_sub (d t) _ _
    have htadd : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ₀+ζ) (x,t.val)*u.interior t x
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t.val)*u.interior t x
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (x,t.val)*u.interior t x
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      rw [← integral_add (htimeInt φ₀) (htimeInt ζ)]
      apply integral_congr_ae
      filter_upwards with t
      change (∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (φ₀+ζ) (x,t.val)*u.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        (∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ₀ (x,t.val)*u.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D)+
        ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ζ (x,t.val)*u.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D
      simp_rw [htime,add_mul]
      exact integral_add (hsectionInt φ₀ t) (hsectionInt ζ t)
    rw [hdsub,integral_sub hd₁ hd₂]
    rw [htadd] at hi₁
    linarith only [hi₁,hi₂]
  let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1,y.2.val)*U y
  let L : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => inner ℝ (PParabolic.Equation.pFlux p (G y))
    (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1,y.2.val))
  let Q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => (N:ℝ)*max (ψ (y.1,y.2.val)-U y) 0*φ (y.1,y.2.val)
  have hFi : Integrable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := hdt.integrable_mul hUlp
  have hLi : Integrable L (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := PParabolic.Equation.Internal.integrable_pFlux_inner p hGlp hdx
  have hQi : Integrable Q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := hRint
  have hweak : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t (w t)+∫ x, L (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      fun t => ∫ x, Q (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hw'.2.2.2.2,hr.2.2] with t ht hs
    have heq := ht (w t)
    have hflux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, L (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hs.2,hwgrad t] with x hx hg
      dsimp only [L]
      rw [hx,hg]
    have hrxn : (∫ x, g x t (u.interior t x)*((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)) x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, Q (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hs.1,hwvalue t] with x hx hv
      dsimp only [Q,g]
      rw [hx,hv]
    rw [hflux,hrxn] at heq
    exact heq
  have hweakI := integral_congr_ae hweak
  rw [integral_add hdw hLi.integral_prod_right] at hweakI
  rw [← integral_prod_symm L hLi,← integral_prod_symm Q hQi] at hweakI
  have htimeI : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t.val)*u.interior t x
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    change _ = ∫ y, F y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    rw [integral_prod_symm F hFi]
    apply integral_congr_ae
    filter_upwards [hr.2.2] with t ht
    apply integral_congr_ae
    exact ht.1.mono fun x hx => congrArg (fun r => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t.val)*r) hx.symm
  rw [htimeI] at hid
  calc
    _ = ∫ y, -F y+L y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
      apply integral_congr_ae
      filter_upwards with y
      dsimp only [F,L,PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,PParabolic.FunctionSpaces.Internal.basisVec]
      ring
    _ = -(∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)+∫ y, L y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
      simpa only [Pi.neg_apply,integral_neg] using integral_add hFi.neg hLi
    _ = ∫ y, Q y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
      change _ = ∫ y, Q y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      simp only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] at hid ⊢
      linarith only [hid,hweakI]

end Wiener.Evolution
