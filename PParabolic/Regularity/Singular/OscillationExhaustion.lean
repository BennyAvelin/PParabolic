/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Scaling.Equation
public import PParabolic.Equation.Weak.Affine.AddConstant
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Regularity.Singular.Lower.EssentialInfimum
public import PParabolic.Regularity.Singular.Lower.RawOrder
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Equation.Scaling.Reception.TimeTranslation
public import PParabolic.Regularity.Singular.Lower.InitialData
public import PParabolic.Regularity.Singular.Lower.BallBoundary
public import PParabolic.Equation.Weak.Trace.Coherence
public import PParabolic.Regularity.Singular.Comparison.OrderedLateral
public import PParabolic.Regularity.Singular.Lower
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.Regularity.Singular.Comparison.RestrictedEnergy
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Equation.Weak.Trace.LocalPath
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Existence.Reaction.HorizonRestriction
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy

/-- The source's shifted radius is positive, strictly smaller, and preserves the top time. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.exists_fixed_top_inner_radius (p : PParabolic.Exponent)
    (K ω R s t : ℝ) (hK : 0 < K) (hω : 0 < ω) (hR : 0 < R)
    (hst : s < t) (ht : t < s+K*ω^(2-p.val)*R^p.val) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      r^p.val = R^p.val-(t-s)/(K*ω^(2-p.val)) ∧
      t+K*ω^(2-p.val)*r^p.val = s+K*ω^(2-p.val)*R^p.val := by
  let C := K*ω^(2-p.val)
  have hC : 0 < C := mul_pos hK (Real.rpow_pos_of_pos hω _)
  let d := R^p.val-(t-s)/C
  have hd : 0 < d := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hC).mpr
    dsimp only [C]
    nlinarith only [ht]
  let r := d^(1/p.val)
  have hr : 0 < r := Real.rpow_pos_of_pos hd _
  have hrp : r^p.val = d := by
    dsimp only [r]
    rw [one_div, Real.rpow_inv_rpow hd.le p.pos.ne']
  refine ⟨r,hr,?_,hrp,?_⟩
  · apply (Real.rpow_lt_rpow_iff hr.le hR.le p.pos).mp
    rw [hrp]
    exact sub_lt_self _ (div_pos (sub_pos.mpr hst) hC)
  · change t+C*r^p.val = s+C*R^p.val
    rw [hrp]
    have hh := div_mul_cancel₀ (t-s) hC.ne'
    dsimp only [d]
    nlinarith only [hh]

/-- The fixed-top radii converge to the original radius as the bottoms converge. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.fixed_top_inner_radii_tendsto (p : PParabolic.Exponent)
    (K ω R s : ℝ) (hK : 0 < K) (hω : 0 < ω) (hR : 0 < R)
    (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun j => (R^p.val-(t j-s)/(K*ω^(2-p.val)))^(1/p.val))
      atTop (𝓝 R) := by
  have hC : K*ω^(2-p.val) ≠ 0 := (mul_pos hK (Real.rpow_pos_of_pos hω _)).ne'
  have hd : Tendsto (fun j => R^p.val-(t j-s)/(K*ω^(2-p.val))) atTop (𝓝 (R^p.val)) := by
    convert tendsto_const_nhds.sub ((ht.sub_const s).div_const (K*ω^(2-p.val))) using 1
    rw [sub_self,zero_div,sub_zero]
  have hh := ((Real.continuous_rpow_const (one_div_nonneg.mpr p.pos.le)).tendsto (R^p.val)).comp hd
  have he : (R^p.val)^(1/p.val) = R := by
    rw [one_div, Real.rpow_rpow_inv hR.le p.pos.ne']
  simpa only [Function.comp_def, he] using hh

/-- An eventual property on all approximants passes to the union of their receivers. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.ae_on_iUnion_of_ae_each {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : ℕ → Set α) (hS : ∀ j, MeasurableSet (S j))
    (P : α → Prop) (hP : ∀ j, ∀ᵐ z ∂μ.restrict (S j), P z) :
    ∀ᵐ z ∂μ.restrict (⋃ j, S j), P z := by
  have heach : ∀ j, ∀ᵐ z ∂μ, z ∈ S j → P z := fun j =>
    (ae_restrict_iff' (hS j)).mp (hP j)
  apply (ae_restrict_iff' (MeasurableSet.iUnion hS)).mpr
  filter_upwards [ae_all_iff.mpr heach] with z hz hmem
  obtain ⟨j,hj⟩ := mem_iUnion.mp hmem
  exact hz j hj

/-- The two source alternatives have a subsequence with the same improved side. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.exists_same_side_subsequence (P Q : ℕ → Prop) (h : ∀ j, P j ∨ Q j) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, P (φ j)) ∨
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, Q (φ j)) := by
  have hh : ∃ᶠ j in atTop, P j ∨ Q j := (Eventually.of_forall h).frequently
  rcases frequently_or_distrib.mp hh with hp | hq
  · exact Or.inl (extraction_of_frequently_atTop hp)
  · exact Or.inr (extraction_of_frequently_atTop hq)

/-- Every point of the open receiver lies in an approximating fixed-top receiver. -/
private theorem fixed_top_receiver_exhaustion {n : ℕ}
    (x0 : PParabolic.Space n) (R s T : ℝ) (r t : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 R)) (ht : Tendsto t atTop (𝓝 s)) :
    ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < R} ×ˢ Ioo ((s+T)/2) T) ⊆
      ⋃ j, ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r j} ×ˢ Ioo ((t j+T)/2) T) := by
  intro z hz
  have hspace : ∀ᶠ j in atTop, PParabolic.spatialLength (z.1-x0) < r j :=
    hr.eventually_const_lt hz.1
  have hmid : Tendsto (fun j => (t j+T)/2) atTop (𝓝 ((s+T)/2)) :=
    (ht.add_const T).div_const 2
  have htime : ∀ᶠ j in atTop, (t j+T)/2 < z.2 := hmid.eventually_lt_const hz.2.1
  obtain ⟨j,hjspace,hjtime⟩ := (hspace.and htime).exists
  exact mem_iUnion.mpr ⟨j,hjspace,hjtime,hz.2.2⟩

/-- A strictly increasing same-side subsequence still exhausts the open receiver. -/
private theorem fixed_top_receiver_subsequence_exhaustion {n : ℕ}
    (x0 : PParabolic.Space n) (R s T : ℝ) (r t : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 R)) (ht : Tendsto t atTop (𝓝 s))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < R} ×ˢ Ioo ((s+T)/2) T) ⊆
      ⋃ j, ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r (φ j)} ×ˢ Ioo ((t (φ j)+T)/2) T) :=
  fixed_top_receiver_exhaustion x0 R s T (r ∘ φ) (t ∘ φ)
    (hr.comp hφ.tendsto_atTop) (ht.comp hφ.tendsto_atTop)

/-- The exact source choices of K, epsilon and theta from positive lower-bound constants. -/
private theorem exists_singular_oscillation_parameters (p : PParabolic.Exponent) (hp : p.val < 2)
    (cStar c β : ℝ) (hcStar : 0 < cStar) (hc : 0 < c) (hβ : 0 < β) :
    ∃ K ε θ : ℝ, 0 < K ∧ 0 < ε ∧ ε ≤ 1/2 ∧ 0 < θ ∧ θ < 1 ∧
      K = cStar*(β/2)^(2-p.val)/2 ∧
      ε = min (1/2) (c*(K/2)^(1/(2-p.val))) ∧ θ = 1-ε := by
  let K := cStar*(β/2)^(2-p.val)/2
  have hK : 0 < K := div_pos (mul_pos hcStar (Real.rpow_pos_of_pos (half_pos hβ) _)) (by norm_num)
  let ε := min (1/2) (c*(K/2)^(1/(2-p.val)))
  have hε : 0 < ε := lt_min (by norm_num) (mul_pos hc (Real.rpow_pos_of_pos (half_pos hK) _))
  have hεhalf : ε ≤ 1/2 := min_le_left _ _
  have _ := hp
  exact ⟨K,ε,1-ε,hK,hε,hεhalf,by linarith only [hεhalf],
    sub_lt_self 1 hε,rfl,rfl,rfl⟩

/-- The source mass threshold fits the intrinsic positivity clock at every radius. -/
private theorem singular_mass_clock_compatible (n : ℕ) (p : PParabolic.Exponent) (hp : p.val < 2)
    (cStar β K ω R mass : ℝ) (hcStar : 0 ≤ cStar) (hβ : 0 < β)
    (hK : K ≤ cStar*(β/2)^(2-p.val)) (hω : 0 < ω) (hR : 0 < R)
    (hmass : (β/2)*ω*R^(n:ℝ) ≤ mass) :
    K*ω^(2-p.val)*R^p.val ≤
      cStar*R^(p.val-(n:ℝ)*(2-p.val))*mass^(2-p.val) := by
  have hβ0 : 0 ≤ β/2 := (half_pos hβ).le
  have hbase : 0 ≤ (β/2)*ω*R^(n:ℝ) :=
    mul_nonneg (mul_nonneg hβ0 hω.le) (Real.rpow_nonneg hR.le _)
  have hm := Real.rpow_le_rpow hbase hmass (sub_pos.mpr hp).le
  have he : R^(p.val-(n:ℝ)*(2-p.val))*((β/2)*ω*R^(n:ℝ))^(2-p.val) =
      (β/2)^(2-p.val)*ω^(2-p.val)*R^p.val := by
    rw [Real.mul_rpow (mul_nonneg hβ0 hω.le) (Real.rpow_nonneg hR.le _),
      Real.mul_rpow hβ0 hω.le,← Real.rpow_mul hR.le]
    calc
      _ = ((β/2)^(2-p.val)*ω^(2-p.val))*
        (R^(p.val-(n:ℝ)*(2-p.val))*R^((n:ℝ)*(2-p.val))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hR]
        congr 2
        ring
  calc
    K*ω^(2-p.val)*R^p.val ≤
      (cStar*(β/2)^(2-p.val))*ω^(2-p.val)*R^p.val :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hω.le _)) (Real.rpow_nonneg hR.le _)
    _ = cStar*(R^(p.val-(n:ℝ)*(2-p.val))*((β/2)*ω*R^(n:ℝ))^(2-p.val)) := by rw [he]; ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (mul_nonneg hcStar (Real.rpow_nonneg hR.le _))

/-- The good-bottom mass alternative is an actual integral identity on each finite slice. -/
private theorem slice_mass_alternative {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (u : α → ℝ) (hu : Integrable u μ) (m M : ℝ) :
    (M-m)*μ.real univ/2 ≤ ∫ x, u x-m ∂μ ∨
      (M-m)*μ.real univ/2 ≤ ∫ x, M-u x ∂μ := by
  have he : (∫ x, u x-m ∂μ)+(∫ x, M-u x ∂μ) = (M-m)*μ.real univ := by
    rw [integral_sub hu (integrable_const m),integral_sub (integrable_const M) hu,
      integral_const,integral_const]
    simp only [smul_eq_mul]
    ring
  by_cases hh : (M-m)*μ.real univ/2 ≤ ∫ x, u x-m ∂μ
  · exact Or.inl hh
  · exact Or.inr (by linarith only [he,lt_of_not_ge hh])

/-- Original raw energy produces the mass alternative on a common full-measure set of times. -/
private theorem energy_slice_mass_alternative {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hb : Bornology.IsBounded D) (a b m M : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (Gu : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      (M-m)*(volume.restrict D).real univ/2 ≤ ∫ x in D, u (x,t)-m ∨
      (M-m)*(volume.restrict D).real univ/2 ≤ ∫ x in D, M-u (x,t) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hu.value_memLp] with t ht
  exact slice_mass_alternative (volume.restrict D) (fun x => u (x,t))
    (ht.integrable p.q_one_lt.le) m M

/-- A source solution on an open neighborhood supplies the true local raw equation
on every closed inner cylinder; no evolution path is smuggled into the premises. -/
private theorem exists_inner_full_solution {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p Ω u)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ Ω) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G ∧ PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u G := by
  obtain ⟨G,hG,hineq⟩ := hu.2
  have hcl : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hab.ne]
  have hE := hG.2 D hD a b hab (hcl.symm ▸ hc.prod isCompact_Icc) (hcl ▸ hQ)
  refine ⟨G,hE,(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hE)),?_⟩
  intro φ
  have hs : PParabolic.spaceTimeCylinder D a b ⊆ Ω := fun z hz => hQ ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  let ψ : PParabolic.Analysis.smoothTestSubmodule Ω := ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hs⟩
  have hi := hineq ψ
  have heq : (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val (fun hh => hz (ψ.property.2.2 hh))
  change (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) = 0 at hi
  rw [heq] at hi
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u G φ.property.2.2,← Measure.volume_eq_prod]
  exact hi

/-- Almost every bottom time of a normalized local weak solution is a Lebesgue
time in the singular range. -/
private theorem normalized_solution_ae_lebesgue_bottom {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p Ω u)
    (a b : ℝ) (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo a b ⊆ Ω) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t := by
  obtain ⟨G,hG,_heq⟩ := hu.2
  have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Ω u G := by
    refine ⟨hu.1.1,hG.1,?_⟩
    intro D hD hc s t hst hQ
    have hcl : closure (PParabolic.spaceTimeCylinder D s t) = closure D ×ˢ Icc s t := by
      rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hst.ne]
    exact hG.2 D hD s t hst (hcl.symm ▸ hc.prod isCompact_Icc) (hcl ▸ hQ)
  exact PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_ae_isLebesgueTime p hraw hroom

open Evolution Singular.Comparison

/-- Spatial restriction preserves a full energy witness, including a forced
one. Homogeneity is deliberately not inferred from the energy carrier. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.restrict_full_energy_witness {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {U D : Set (PParabolic.Space n)} {hoU : IsOpen U} {hbU : Bornology.IsBounded U}
    {hoD : IsOpen D} {hbD : Bornology.IsBounded D} {a b : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hUD : U ⊆ D)
    {P : PParabolic.FunctionSpaces.Evolution.HPath D a b} {z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hoD}
    {d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoD hbD}
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoD hbD hp P z d) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoU hbU hp (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD P)
      (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD (z t)) (fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD (d t)) := by
  refine ⟨(PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hoD hoU hUD).comp_memLp' h.1,
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hUD).comp_memLp' h.2.1,?_,?_⟩
  · filter_upwards [h.2.2.1] with t ht
    have hv : ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] (P.interior t : PParabolic.Space n → ℝ) :=
      ht.filter_mono (ae_mono (Measure.restrict_mono hUD le_rfl))
    exact (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p hoD hoU hUD (z t)).trans
      (hv.trans (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hUD (P.interior t)).symm)
  · intro v φ hφ hc hs
    have he := h.2.2.2 (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD v) φ hφ hc hs
    calc
      _ = (∫ t, inner ℝ (P.interior t)
          ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hoD) (hbD := hbD) hUD v)) hp))*
          deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => congrArg (fun x : ℝ => x*deriv φ t.val)
          (PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictValue_inner_zeroExtension hp hUD (P.interior t) v)
      _ = _ := he

/-- Original bounded local weak data produce an UNFORCED full inner energy
witness. The cutoff is constructed internally; its forced outer derivative is
restricted through zero extensions of inner tests, where the cutoff is one. -/
private theorem exists_inner_homogeneous_energy_witness {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u G) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, |u y| ≤ M)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hUD : closure U ⊆ D) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath U a b) (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hU)
      (d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hU (hcU.isBounded.subset subset_closure)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hU (hcU.isBounded.subset subset_closure) hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hU (hcU.isBounded.subset subset_closure) hp (fun _ => 0) z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => u (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => G (x,t.val)) := by
  obtain ⟨q,hq,hcq,hsq,_hq01,hqone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcU hD hUD
  have hUD' : U ⊆ D := subset_closure.trans hUD
  have hqU (x : PParabolic.Space n) (hx : x ∈ U) : q =ᶠ[𝓝 x] (fun _ => 1) :=
    eventually_nhdsSet_iff_forall.1 hqone x (subset_closure hx)
  have hqval (x : PParabolic.Space n) (hx : x ∈ U) : q x = 1 := (hqU x hx).self_of_nhds
  have hqgrad (x : PParabolic.Space n) (hx : x ∈ U) : PParabolic.FunctionSpaces.smoothSpatialGradient q x = 0 := by
    apply PiLp.ext
    intro i
    change fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
    rw [(hqU x hx).fderiv_eq,fderiv_const_apply]
    rfl
  obtain ⟨P,z,d,hW,hPr,hGr,hdr⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.exists_cutoff_energyPath_of_energyOn
    (hn := hn) (ho := hD) (hb := hbD) hp hab hu hE hM hbound q hq hcq hsq
  let hbU := hcU.isBounded.subset subset_closure
  let Pi := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hUD' P
  let zi := fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p hD hU hUD' (z t)
  let di := fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual (hn := hn) (hoD := hD) (hbD := hbD) (hoU := hU) (hbU := hbU) hUD' (d t)
  have hWi : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hU hbU hp Pi zi di := PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.restrict_full_energy_witness hp hUD' hW
  have hPi : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (Pi.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => u (x,t.val) := by
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath_raw (R := fun y => q y.1*u y) hUD' P hPr] with t ht
    filter_upwards [ht,ae_restrict_mem hU.measurableSet] with x hx hxU
    rw [hx,hqval x hxU,one_mul]
  have hGi : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((zi t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U]
      fun x => G (x,t.val) := by
    filter_upwards [hGr] with t ht
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae p hD hU hUD' (z t),
      ae_mono (Measure.restrict_mono hUD' le_rfl) ht,ae_restrict_mem hU.measurableSet] with x hx hqx hxU
    rw [hx,hqx,hqval x hxU,hqgrad x hxU,one_smul,smul_zero,add_zero]
  refine ⟨Pi,zi,di,hWi,?_,hPi,hGi⟩
  filter_upwards [hdr,hGi] with t ht hGt
  intro v
  have houter : (fun x => inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
      (q x • (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hD) (hbD := hbD) hUD' v).gradientLp x+
        (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension (hoD := hD) (hbD := hbD) hUD' v).scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient q x))
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] U.indicator (fun x => inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x)) := by
    filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_gradientLp_ae hUD' v,
      PParabolic.FunctionSpaces.DirichletSpace.zeroExtension_scalarLp_ae hUD' v] with x hxG hxV
    rw [hxG,hxV]
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU,indicator_of_mem hxU,indicator_of_mem hxU,
        hqval x hxU,hqgrad x hxU,one_smul,smul_zero,add_zero]
    · rw [indicator_of_notMem hxU,indicator_of_notMem hxU,indicator_of_notMem hxU,
        smul_zero,zero_smul,add_zero,inner_zero_right]
  have hint := PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.integral_eq_inner_of_indicator hU hUD' houter
  have hgrad : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zi t).val.snd x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure U) =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure U := by
    apply integral_congr_ae
    filter_upwards [hGt] with x hx
    rw [hx]
  change d t (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD' v)+
    (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zi t).val.snd x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure U) = _
  rw [ht (PParabolic.FunctionSpaces.DirichletSpace.zeroExtension hUD' v),hint,hgrad]
  simp only [zero_mul,integral_zero,neg_add_cancel]

/-- Source-facing composition: the ORIGINAL open-neighborhood weak solution
and its actual bound produce the homogeneous inner witness, not an assumed path. -/
private theorem bounded_solution_inner_homogeneous_energy_witness {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (Ω : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p Ω u)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, |u y| ≤ M)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D) :
    ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (P : PParabolic.FunctionSpaces.Evolution.HPath U a b) (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hU)
      (d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hU (hcU.isBounded.subset subset_closure)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hU (hcU.isBounded.subset subset_closure) hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hU (hcU.isBounded.subset subset_closure) hp (fun _ => 0) z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => u (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => G (x,t.val)) := by
  obtain ⟨G,hE,H⟩ := exists_inner_full_solution p Ω u hu D hD hcD a b hab hQ
  obtain ⟨P,z,d,hW,he,hPr,hGr⟩ := exists_inner_homogeneous_energy_witness hn p hD
    (hcD.isBounded.subset subset_closure) hab hp H hE hM hbound U hU hcU hUD
  exact ⟨G,P,z,d,hW,he,hPr,hGr⟩

/-- Actual raw nonnegativity passes to the inner homogeneous H path on the
same common full-measure time set required by zero-Dirichlet/full comparison. -/
private theorem raw_nonnegative_inner_path {n : ℕ} {U : Set (PParabolic.Space n)} {a b : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {P : PParabolic.FunctionSpaces.Evolution.HPath U a b}
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => u (x,t.val))
    (hu : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b, 0 ≤ u y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ P.interior t x := by
  have hn : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ u (x,t.val) :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hu)
  filter_upwards [hP,hn] with t ht hnt
  filter_upwards [ht,hnt] with x hx hnx
  rw [hx]
  exact hnx

/-- The actual bounded nonnegative L2 source value supplies its supported initial
datum as an L2 class, with genuine mass integrability and initial order. -/
private theorem exists_supported_initial_value {n : ℕ} {U S : Set (PParabolic.Space n)}
    (hbU : Bornology.IsBounded U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (H : PParabolic.FunctionSpaces.ValueLp U) {M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ H x ∧ H x ≤ M) :
    ∃ w0 : PParabolic.FunctionSpaces.ValueLp U,
      (w0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] S.indicator (H : PParabolic.Space n → ℝ) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ w0 x ∧ w0 x ≤ M) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ S → w0 x = 0) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, w0 x ≤ H x) ∧
      Integrable (fun x => w0 x) (PParabolic.FunctionSpaces.spatialMeasure U) ∧
      Integrable (fun x => H x) (PParabolic.FunctionSpaces.spatialMeasure S) ∧
      (∫ x, w0 x ∂PParabolic.FunctionSpaces.spatialMeasure U) = ∫ x, H x ∂PParabolic.FunctionSpaces.spatialMeasure S := by
  classical
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure U) := isFiniteMeasure_restrict.mpr hbU.measure_lt_top.ne
  have hm : MemLp (S.indicator (H : PParabolic.Space n → ℝ)) 2 (PParabolic.FunctionSpaces.spatialMeasure U) := (Lp.memLp H).indicator hS.nullMeasurableSet
  let w0 := hm.toLp (S.indicator (H : PParabolic.Space n → ℝ))
  have hval : (w0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] S.indicator (H : PParabolic.Space n → ℝ) := hm.coeFn_toLp
  have hi : Integrable (fun x => H x) (PParabolic.FunctionSpaces.spatialMeasure U) := (Lp.memLp H).integrable (by norm_num)
  refine ⟨w0,hval,?_,?_,?_,(Lp.memLp w0).integrable (by norm_num),
    hi.mono_measure (Measure.restrict_mono hSU le_rfl),?_⟩
  · filter_upwards [hval,hH] with x hx hHx
    rw [hx]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
      exact hHx
    · rw [indicator_of_notMem hxS]
      exact ⟨le_rfl,hM⟩
  · filter_upwards [hval] with x hx
    intro hxS
    rw [hx,indicator_of_notMem hxS]
  · filter_upwards [hval,hH] with x hx hHx
    rw [hx]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS]
    · rw [indicator_of_notMem hxS]
      exact hHx.1
  · rw [integral_congr_ae hval,integral_indicator hS]
    change (∫ x, H x ∂(volume.restrict U).restrict S) = _
    rw [Measure.restrict_restrict_of_subset hSU]

/-- Assuming the supported datum is nonnegative and bounded by `M` (`hH`), it
has a bounded zero-boundary homogeneous evolution on the stated interval. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.exists_supported_homogeneous_evolution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {U S : Set (PParabolic.Space n)} (hU : IsOpen U) (hbU : Bornology.IsBounded U) (hlU : PParabolic.Analysis.HasLipschitzBoundary U)
    (hS : MeasurableSet S) (hSU : S ⊆ U)
    (a b : ℝ) (hab : a < b) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (H : PParabolic.FunctionSpaces.ValueLp U) {M : ℝ} (hM : 0 ≤ M)
    (hH : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ H x ∧ H x ≤ M) :
    ∃ (w0 : PParabolic.FunctionSpaces.ValueLp U) (w : PParabolic.FunctionSpaces.Evolution.HPath U a b),
      (w0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] S.indicator (H : PParabolic.Space n → ℝ) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ w0 x ∧ w0 x ≤ M) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ S → w0 x = 0) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, w0 x ≤ H x) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hU hbU hp hab w0 (fun _ _ _ => 0) w ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ w t x ∧ w t x ≤ M) ∧
      Integrable (fun x => w0 x) (PParabolic.FunctionSpaces.spatialMeasure U) ∧
      Integrable (fun x => H x) (PParabolic.FunctionSpaces.spatialMeasure S) ∧
      (∫ x, w0 x ∂PParabolic.FunctionSpaces.spatialMeasure U) = ∫ x, H x ∂PParabolic.FunctionSpaces.spatialMeasure S := by
  obtain ⟨w0,hval,h0,hS0,hord,hi0,hiH,hmass⟩ := Wiener.LocalEnergy.exists_supported_initial_value hbU hS hSU H hM hH
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction U a b 0 (fun _ _ _ => 0) :=
    ⟨⟨fun _ => measurable_const.nullMeasurable,Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ => ⟨fun _ => abs_zero.le,antitone_const⟩⟩
  obtain ⟨w,hw,_hW,_huniq⟩ := PParabolic.Existence.Internal.Evolution.FullE5Provider.exists_unique_reaction_evolution n hn p hp U hU hbU hlU a b hab
    0 (fun _ _ _ => 0) hg w0
  have hbound := hw.interval_invariant hp hab hg h0
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  exact ⟨w0,w,hval,h0,hS0,hord,hw,hbound,hi0,hiH,hmass⟩

/-- The actual AE raw slices of the homogeneous H path supply bounded supported
initial data and their zero-boundary evolutions, with the original raw mass. -/
private theorem ae_supported_evolution_from_raw_path {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {U S : Set (PParabolic.Space n)} (hU : IsOpen U) (hbU : Bornology.IsBounded U) (hlU : PParabolic.Analysis.HasLipschitzBoundary U)
    (hS : MeasurableSet S) (hSU : S ⊆ U) {a b : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {P : PParabolic.FunctionSpaces.Evolution.HPath U a b}
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => u (x,t.val))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b, 0 ≤ u y ∧ u y ≤ M)
    (A B : ℝ) (hAB : A < B) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∃ (w0 : PParabolic.FunctionSpaces.ValueLp U) (w : PParabolic.FunctionSpaces.Evolution.HPath U A B),
      (w0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] S.indicator (fun x => u (x,t.val)) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ w0 x ∧ w0 x ≤ M) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ S → w0 x = 0) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, w0 x ≤ P.interior t x) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hU hbU hp hAB w0 (fun _ _ _ => 0) w ∧
      (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime A B, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ w s x ∧ w s x ≤ M) ∧
      Integrable (fun x => w0 x) (PParabolic.FunctionSpaces.spatialMeasure U) ∧
      Integrable (fun x => u (x,t.val)) (PParabolic.FunctionSpaces.spatialMeasure S) ∧
      (∫ x, w0 x ∂PParabolic.FunctionSpaces.spatialMeasure U) = ∫ x, u (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure S := by
  have hbnd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ u (x,t.val) ∧ u (x,t.val) ≤ M :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hbound)
  filter_upwards [hP,hbnd] with t ht hMt
  have hHt : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ P.interior t x ∧ P.interior t x ≤ M := by
    filter_upwards [ht,hMt] with x hx hMx
    rw [hx]
    exact hMx
  obtain ⟨w0,w,hval,h0,hS0,hord,hw,hall,hi0,hiH,hmass⟩ := PParabolic.Regularity.Internal.LocalEnergy.exists_supported_homogeneous_evolution hn p
    hU hbU hlU hS hSU A B hAB hp (P.interior t) hM hHt
  have hts : (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure S] (fun x => u (x,t.val)) :=
    ht.filter_mono (ae_mono (Measure.restrict_mono hSU le_rfl))
  refine ⟨w0,w,hval.trans ?_,h0,hS0,hord,hw,hall,hi0,hiH.congr hts,?_⟩
  · filter_upwards [ht] with x hx
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS,indicator_of_mem hxS,hx]
    · rw [indicator_of_notMem hxS,indicator_of_notMem hxS]
  · exact hmass.trans (integral_congr_ae hts)

/-- Original bounded nonnegative local weak data produce, at actual AE source
times, the supported raw initial datum and its bounded zero-boundary evolution.
Neither a homogeneous outer path nor an initial datum/evolution is assumed. -/
private theorem bounded_nonnegative_solution_ae_supported_evolution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (Ω : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p Ω u)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hlU : PParabolic.Analysis.HasLipschitzBoundary U) (hUD : closure U ⊆ D)
    (S : Set (PParabolic.Space n)) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (A B : ℝ) (hAB : A < B) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath U a b) (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hU)
      (d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hU (hcU.isBounded.subset subset_closure)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hU (hcU.isBounded.subset subset_closure) hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hU (hcU.isBounded.subset subset_closure) hp (fun _ => 0) z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => u (x,t.val)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∃ (w0 : PParabolic.FunctionSpaces.ValueLp U) (w : PParabolic.FunctionSpaces.Evolution.HPath U A B),
        (w0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] S.indicator (fun x => u (x,t.val)) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ w0 x ∧ w0 x ≤ M) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ S → w0 x = 0) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, w0 x ≤ P.interior t x) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hU (hcU.isBounded.subset subset_closure) hp hAB w0 (fun _ _ _ => 0) w ∧
        (∀ s : PParabolic.FunctionSpaces.Evolution.ClosedTime A B, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ w s x ∧ w s x ≤ M) ∧
        Integrable (fun x => w0 x) (PParabolic.FunctionSpaces.spatialMeasure U) ∧
        Integrable (fun x => u (x,t.val)) (PParabolic.FunctionSpaces.spatialMeasure S) ∧
        (∫ x, w0 x ∂PParabolic.FunctionSpaces.spatialMeasure U) = ∫ x, u (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure S := by
  have hnorm : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, |u y| ≤ M := by
    filter_upwards [hbound] with y hy
    rw [abs_of_nonneg hy.1]
    exact hy.2
  obtain ⟨G,P,z,d,hW,heq,hPr,_hGr⟩ := bounded_solution_inner_homogeneous_energy_witness hn p hp Ω u hu D hD hcD
    a b hab hQ hM hnorm U hU hcU hUD
  have hboundU : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b, 0 ≤ u y ∧ u y ≤ M :=
    hbound.filter_mono (ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD) (Subset.rfl : Ioo a b ⊆ Ioo a b)))
  exact ⟨P,z,d,hW,heq,hPr,ae_supported_evolution_from_raw_path hn p hU (hcU.isBounded.subset subset_closure)
    hlU hS hSU hPr hM hboundU A B hAB hp⟩

/-- Reconstruct the actual homogeneous witness on a later-bottom interval and
identify its initial value with the original continuous path. The equation on
the shorter interval comes from the original PDE, not from path restriction. -/
private theorem exists_later_bottom_homogeneous_witness {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (Ω : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p Ω u)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (a b : ℝ) (hQ : closure D ×ˢ Icc a b ⊆ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, |u y| ≤ M)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    (P : PParabolic.FunctionSpaces.Evolution.HPath U a b)
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => u (x,t.val))
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    ∃ (Q : PParabolic.FunctionSpaces.Evolution.HPath U t.val b) (z : PParabolic.FunctionSpaces.Evolution.Time t.val b → PParabolic.Sobolev p hU)
      (d : PParabolic.FunctionSpaces.Evolution.Time t.val b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hU (hcU.isBounded.subset subset_closure)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hU (hcU.isBounded.subset subset_closure) hp Q z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hU (hcU.isBounded.subset subset_closure) hp (fun _ => 0) z d ∧
      (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure t.val b, (Q.interior τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => u (x,τ.val)) ∧
      Q (PParabolic.FunctionSpaces.Evolution.initialTime t.property.2) = P.interior t := by
  have hQs : closure D ×ˢ Icc t.val b ⊆ Ω := by
    intro y hy
    exact hQ ⟨hy.1,⟨t.property.1.le.trans hy.2.1,hy.2.2⟩⟩
  have hbs : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D t.val b, |u y| ≤ M :=
    hbound.filter_mono (ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.rfl : D ⊆ D)
      (Ioo_subset_Ioo t.property.1.le le_rfl)))
  obtain ⟨G,Q,z,d,hW,he,hQr,_hGr⟩ := bounded_solution_inner_homogeneous_energy_witness
    hn p hp Ω u hu D hD hcD t.val b t.property.2 hQs hM hbs U hU hcU hUD
  have heq := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictPath_eq_of_raw t.property.2 t.property.1.le le_rfl P Q hP hQr
  refine ⟨Q,z,d,hW,he,hQr,?_⟩
  rw [← heq]
  rfl

/-- Original bounded nonnegative weak data produce supported evolutions on
their actual good-bottom intervals, ordered below the original solution. Both
the homogeneous comparison path and its initial identification are constructed. -/
private theorem bounded_nonnegative_solution_ae_ordered_supported_evolution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (Ω : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p Ω u)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hlU : PParabolic.Analysis.HasLipschitzBoundary U) (hUD : closure U ⊆ D)
    (S : Set (PParabolic.Space n)) (hS : MeasurableSet S) (hSU : S ⊆ U) :
    ∃ P : PParabolic.FunctionSpaces.Evolution.HPath U a b,
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => u (x,t.val)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∃ (w0 : PParabolic.FunctionSpaces.ValueLp U) (w : PParabolic.FunctionSpaces.Evolution.HPath U t.val b),
        (w0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] S.indicator (fun x => u (x,t.val)) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ w0 x ∧ w0 x ≤ M) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ S → w0 x = 0) ∧
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hU (hcU.isBounded.subset subset_closure) hp t.property.2 w0 (fun _ _ _ => 0) w ∧
        (∀ σ : PParabolic.FunctionSpaces.Evolution.ClosedTime t.val b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ w σ x ∧ w σ x ≤ M) ∧
        (∀ σ : PParabolic.FunctionSpaces.Evolution.ClosedTime t.val b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
          w σ x ≤ P (PParabolic.Equation.LocalEnergy.Weak.Trace.closedWindowInclusion t.property.1.le le_rfl σ) x) ∧
        (∀ᵐ σ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure t.val b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, w.interior σ x ≤ u (x,σ.val)) ∧
        Integrable (fun x => w0 x) (PParabolic.FunctionSpaces.spatialMeasure U) ∧
        Integrable (fun x => u (x,t.val)) (PParabolic.FunctionSpaces.spatialMeasure S) ∧
        (∫ x, w0 x ∂PParabolic.FunctionSpaces.spatialMeasure U) = ∫ x, u (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure S := by
  have hnorm : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, |u y| ≤ M := by
    filter_upwards [hbound] with y hy
    rw [abs_of_nonneg hy.1]
    exact hy.2
  obtain ⟨G,P,z,d,_hW,_he,hPr,_hGr⟩ := bounded_solution_inner_homogeneous_energy_witness
    hn p hp Ω u hu D hD hcD a b hab hQ hM hnorm U hU hcU hUD
  have hboundU : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b, 0 ≤ u y ∧ u y ≤ M :=
    hbound.filter_mono (ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (Subset.rfl : Ioo a b ⊆ Ioo a b)))
  have hbnd : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ u (x,t.val) ∧ u (x,t.val) ≤ M :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hboundU)
  refine ⟨P,hPr,?_⟩
  filter_upwards [hPr,hbnd] with t ht hMt
  have hPt : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ P.interior t x ∧ P.interior t x ≤ M := by
    filter_upwards [ht,hMt] with x hx hMx
    rw [hx]
    exact hMx
  obtain ⟨w0,w,hval,h0,hS0,hord,hw,hall,hi0,hiP,hmass⟩ := PParabolic.Regularity.Internal.LocalEnergy.exists_supported_homogeneous_evolution
    hn p hU (hcU.isBounded.subset subset_closure) hlU hS hSU t.val b t.property.2 hp (P.interior t) hM hPt
  obtain ⟨Q,zQ,dQ,hWQ,heQ,hQr,hQi⟩ := exists_later_bottom_homogeneous_witness
    hn p hp Ω u hu D hD hcD a b hQ hM hnorm U hU hcU hUD P hPr t
  have hnn : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure t.val b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ Q.interior τ x := by
    apply raw_nonnegative_inner_path hQr
    exact ((hboundU.mono fun _ h => h.1).filter_mono
      (ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.rfl : U ⊆ U)
        (Ioo_subset_Ioo t.property.1.le le_rfl))))
  obtain ⟨hwi,zw,dw,hWw⟩ := hw
  have hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, w (PParabolic.FunctionSpaces.Evolution.initialTime t.property.2) x ≤ Q (PParabolic.FunctionSpaces.Evolution.initialTime t.property.2) x := by
    rw [hwi,hQi]
    exact hord
  have horder := PParabolic.Regularity.Internal.LocalEnergy.Singular.zeroDirichlet_le_full_of_initial_le hp t.property.2 hWw hWQ heQ hnn hinit
  have hpath := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictPath_eq_of_raw t.property.2 t.property.1.le le_rfl P Q hPr hQr
  have hts : (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure S] fun x => u (x,t.val) :=
    ht.filter_mono (ae_mono (Measure.restrict_mono hSU le_rfl))
  refine ⟨w0,w,?_,h0,hS0,⟨hwi,zw,dw,hWw⟩,hall,?_,?_,hi0,hiP.congr hts,hmass.trans (integral_congr_ae hts)⟩
  · apply hval.trans
    filter_upwards [ht] with x hx
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS,indicator_of_mem hxS,hx]
    · rw [indicator_of_notMem hxS,indicator_of_notMem hxS]
  · intro σ
    have ho := horder σ
    rw [← hpath] at ho
    exact ho
  · filter_upwards [hQr] with σ hσ
    filter_upwards [horder (PParabolic.FunctionSpaces.Evolution.Time.toClosed σ),hσ] with x hx hux
    exact hx.trans_eq hux

/-- The genuine auxiliary evolution can be kept on elapsed time starting at
zero, as required by the singular lower theorem. Its translated restriction
is compared with the original homogeneous solution on the actual overlap. -/
private theorem bounded_nonnegative_solution_ae_ordered_elapsed_evolution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (Ω : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSolution p Ω u)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hcD : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ Ω)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hlU : PParabolic.Analysis.HasLipschitzBoundary U) (hUD : closure U ⊆ D)
    (S : Set (PParabolic.Space n)) (hS : MeasurableSet S) (hSU : S ⊆ U) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∃ (w0 : PParabolic.FunctionSpaces.ValueLp U) (w : PParabolic.FunctionSpaces.Evolution.HPath U 0 (b-a)),
      (w0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] S.indicator (fun x => u (x,t.val)) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ w0 x ∧ w0 x ≤ M) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ S → w0 x = 0) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hU (hcU.isBounded.subset subset_closure) hp (sub_pos.mpr hab) w0 (fun _ _ _ => 0) w ∧
      (∀ σ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 (b-a), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ w σ x ∧ w σ x ≤ M) ∧
      (∀ᵐ σ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure t.val b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
        w (⟨σ.val-t.val, sub_nonneg.mpr σ.property.1.le,
          by linarith only [σ.property.2,t.property.1]⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 (b-a)) x ≤ u (x,σ.val)) ∧
      Integrable (fun x => w0 x) (PParabolic.FunctionSpaces.spatialMeasure U) ∧
      Integrable (fun x => u (x,t.val)) (PParabolic.FunctionSpaces.spatialMeasure S) ∧
      (∫ x, w0 x ∂PParabolic.FunctionSpaces.spatialMeasure U) = ∫ x, u (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure S := by
  obtain ⟨P,z,d,_hW,_he,hPr,hgood⟩ := bounded_nonnegative_solution_ae_supported_evolution
    hn p hp Ω u hu D hD hcD a b hab hQ hM hbound U hU hcU hlU hUD S hS hSU 0 (b-a) (sub_pos.mpr hab)
  have hnorm : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, |u y| ≤ M := by
    filter_upwards [hbound] with y hy
    rw [abs_of_nonneg hy.1]
    exact hy.2
  have hboundU : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b, 0 ≤ u y :=
    (hbound.mono fun _ h => h.1).filter_mono
      (ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD) (Subset.rfl : Ioo a b ⊆ Ioo a b)))
  filter_upwards [hgood] with t ht
  obtain ⟨w0,w,hval,h0,hS0,hord,hw,hall,hi0,hiu,hmass⟩ := ht
  have hB : b ≤ t.val+(b-a) := by linarith only [t.property.1]
  let W := (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath t.val w).restrictHorizon hB
  have hWr : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hU (hcU.isBounded.subset subset_closure) hp
      t.property.2 w0 (fun _ _ _ => 0) W :=
    (PParabolic.Equation.Internal.Reception.TimeTranslation.shift_solution (sub_pos.mpr hab) hw t.val).restrictHorizon t.property.2 hB
  obtain ⟨Q,zQ,dQ,hWQ,heQ,hQr,hQi⟩ := exists_later_bottom_homogeneous_witness
    hn p hp Ω u hu D hD hcD a b hQ hM hnorm U hU hcU hUD P hPr t
  have hnn : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure t.val b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ Q.interior τ x := by
    apply raw_nonnegative_inner_path hQr
    exact hboundU.filter_mono (ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.rfl : U ⊆ U)
      (Ioo_subset_Ioo t.property.1.le le_rfl)))
  have hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, W (PParabolic.FunctionSpaces.Evolution.initialTime t.property.2) x ≤ Q (PParabolic.FunctionSpaces.Evolution.initialTime t.property.2) x := by
    rw [hWr.1,hQi]
    exact hord
  obtain ⟨zW,dW,hWW⟩ := hWr.2
  have horder := PParabolic.Regularity.Internal.LocalEnergy.Singular.zeroDirichlet_le_full_of_initial_le hp t.property.2 hWW hWQ heQ hnn hinit
  refine ⟨w0,w,hval,h0,hS0,hw,hall,?_,hi0,hiu,hmass⟩
  filter_upwards [hQr] with σ hσ
  filter_upwards [horder (PParabolic.FunctionSpaces.Evolution.Time.toClosed σ),hσ] with x hx hux
  exact hx.trans_eq hux

/-- The literal singular lower constants apply to the actual supported
auxiliary, and comparison transfers their bound to the ORIGINAL raw solution.
Constants precede every domain, time, radius and source value. -/
private theorem exists_raw_nonnegative_slice_lower_constants (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ cStar c : ℝ, 0 < cStar ∧ 0 < c ∧
    ∀ (Ω : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSolution p Ω u →
    ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D), IsCompact (closure D) →
    ∀ (a b M : ℝ), a < b → closure D ×ˢ Icc a b ⊆ Ω → 0 ≤ M →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M) →
    ∀ (R : ℝ), 0 < R → closure (PParabolic.euclideanBall (n := n) (6*R)) ⊆ D →
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      0 < (∫ x in PParabolic.euclideanBall R, u (x,t.val)) →
      ∀ᵐ σ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure t.val b,
        σ.val-t.val ≤ cStar*R^(p.val-(n:ℝ)*(2-p.val))*(∫ x in PParabolic.euclideanBall R, u (x,t.val))^(2-p.val) →
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          c*((σ.val-t.val)/R^p.val)^(1/(2-p.val)) ≤ u (x,σ.val) := by
  obtain ⟨cStar,c,hcStar,hc,hlower⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_energy_lower_constants n hn p hpLow hpHigh
  refine ⟨cStar,c,hcStar,hc,?_⟩
  intro Ω u hu D hD hcD a b M hab hQ hM hbound R hR hUD
  let hp := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  have hSU : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (6*R) := by
    intro x hx
    change PParabolic.spatialLength x < 6*R
    linarith only [show PParabolic.spatialLength x < R from hx,hR]
  have hgood := bounded_nonnegative_solution_ae_ordered_elapsed_evolution hn p hp Ω u hu D hD hcD
    a b hab hQ hM hbound (PParabolic.euclideanBall (6*R)) (PParabolic.Analysis.isOpen_euclideanBall _)
    (PParabolic.Analysis.isBounded_euclideanBall _).isCompact_closure
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall (mul_pos (by norm_num) hR)) hUD
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet hSU
  filter_upwards [hgood] with t ht
  obtain ⟨w0,w,_hval,h0,hs,hw,_hb,hord,_hi0,_hiu,hmass⟩ := ht
  have hmass0 : (∫ x in PParabolic.euclideanBall R, w0 x) = ∫ x in PParabolic.euclideanBall R, u (x,t.val) := by
    have he := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.restricted_supported_datum_mass (PParabolic.euclideanBall (6*R)) (PParabolic.euclideanBall R)
      (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet hSU w0 (w0 : PParabolic.Space n → ℝ) EventuallyEq.rfl hs
    exact he.symm.trans hmass
  intro hpos
  have hpos0 : 0 < ∫ x in PParabolic.euclideanBall R, w0 x := hmass0.symm ▸ hpos
  filter_upwards [hord] with σ hσ
  intro hclock
  let τ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 (b-a) := ⟨σ.val-t.val,sub_nonneg.mpr σ.property.1.le,
    by linarith only [σ.property.2,t.property.1]⟩
  have hτ : 0 < τ.val := sub_pos.mpr σ.property.1
  have hclock0 : τ.val ≤ cStar*R^(p.val-(n:ℝ)*(2-p.val))*(∫ x in PParabolic.euclideanBall R, w0 x)^(2-p.val) := by
    rw [hmass0]
    exact hclock
  have he := hlower R (b-a) M hR (sub_pos.mpr hab) w0 w h0 hs hw hpos0 τ hτ hclock0
  have hae : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      essInf (fun x => (w τ x : EReal)) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ≤ (w τ x : EReal) := ae_essInf_le
  have ho : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), w τ x ≤ u (x,σ.val) :=
    hσ.filter_mono (ae_mono (Measure.restrict_mono hSU le_rfl))
  filter_upwards [hae,ho] with x hx hox
  exact (EReal.coe_le_coe_iff.mp (he.trans hx)).trans hox

/-- The full raw equation already supplies a later-bottom homogeneous witness;
its continuous initial trace is identified through the original raw path. -/
private theorem exists_later_bottom_homogeneous_witness_of_full_energy {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (a b : ℝ) {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u G) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, |u y| ≤ M)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U)) (hUD : closure U ⊆ D)
    (P : PParabolic.FunctionSpaces.Evolution.HPath U a b)
    (hP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => u (x,t.val))
    (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    ∃ (Q : PParabolic.FunctionSpaces.Evolution.HPath U t.val b) (z : PParabolic.FunctionSpaces.Evolution.Time t.val b → PParabolic.Sobolev p hU)
      (d : PParabolic.FunctionSpaces.Evolution.Time t.val b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hU (hcU.isBounded.subset subset_closure)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hU (hcU.isBounded.subset subset_closure) hp Q z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p hU (hcU.isBounded.subset subset_closure) hp (fun _ => 0) z d ∧
      (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure t.val b, (Q.interior τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] fun x => u (x,τ.val)) ∧
      Q (PParabolic.FunctionSpaces.Evolution.initialTime t.property.2) = P.interior t := by
  have htimes : Ioo t.val b ⊆ Ioo a b := Ioo_subset_Ioo t.property.1.le le_rfl
  obtain ⟨Q,z,d,hW,he,hQr,_hGr⟩ := exists_inner_homogeneous_energy_witness hn p hD hbD
    t.property.2 hp ((PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.restrict (h := hu) (Subset.rfl : D ⊆ D) t.property.1.le le_rfl))
    ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) (Subset.rfl : D ⊆ D) htimes)) hM
    (hbound.filter_mono (ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.rfl : D ⊆ D) htimes))) U hU hcU hUD
  have heq := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictPath_eq_of_raw t.property.2 t.property.1.le le_rfl P Q hP hQr
  refine ⟨Q,z,d,hW,he,hQr,?_⟩
  rw [← heq]
  rfl

/-- Genuine full raw energy and its equation construct the elapsed-time
auxiliary and its order, without requiring an additional neighborhood or path. -/
private theorem full_energy_ae_ordered_elapsed_evolution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (a b : ℝ) (hab : a < b) {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u G) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hcU : IsCompact (closure U))
    (hlU : PParabolic.Analysis.HasLipschitzBoundary U) (hUD : closure U ⊆ D)
    (S : Set (PParabolic.Space n)) (hS : MeasurableSet S) (hSU : S ⊆ U) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∃ (w0 : PParabolic.FunctionSpaces.ValueLp U) (w : PParabolic.FunctionSpaces.Evolution.HPath U 0 (b-a)),
      (w0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure U] S.indicator (fun x => u (x,t.val)) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ w0 x ∧ w0 x ≤ M) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, x ∉ S → w0 x = 0) ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hU (hcU.isBounded.subset subset_closure) hp (sub_pos.mpr hab) w0 (fun _ _ _ => 0) w ∧
      (∀ σ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 (b-a), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ w σ x ∧ w σ x ≤ M) ∧
      (∀ᵐ σ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure t.val b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U,
        w (⟨σ.val-t.val, sub_nonneg.mpr σ.property.1.le,
          by linarith only [σ.property.2,t.property.1]⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 (b-a)) x ≤ u (x,σ.val)) ∧
      Integrable (fun x => w0 x) (PParabolic.FunctionSpaces.spatialMeasure U) ∧
      Integrable (fun x => u (x,t.val)) (PParabolic.FunctionSpaces.spatialMeasure S) ∧
      (∫ x, w0 x ∂PParabolic.FunctionSpaces.spatialMeasure U) = ∫ x, u (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure S := by
  have hnorm : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, |u y| ≤ M := by
    filter_upwards [hbound] with y hy
    rw [abs_of_nonneg hy.1]
    exact hy.2
  obtain ⟨P,z,d,_hW,_he,hPr,_hGr⟩ := exists_inner_homogeneous_energy_witness hn p hD hbD hab hp
    hu hE hM hnorm U hU hcU hUD
  have hboundU : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b, 0 ≤ u y ∧ u y ≤ M :=
    hbound.filter_mono (ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_closure.trans hUD)
      (Subset.rfl : Ioo a b ⊆ Ioo a b)))
  have hgood := ae_supported_evolution_from_raw_path hn p hU (hcU.isBounded.subset subset_closure) hlU
    hS hSU hPr hM hboundU 0 (b-a) (sub_pos.mpr hab) hp
  filter_upwards [hgood] with t ht
  obtain ⟨w0,w,hval,h0,hS0,hord,hw,hall,hi0,hiu,hmass⟩ := ht
  have hB : b ≤ t.val+(b-a) := by linarith only [t.property.1]
  let W := (PParabolic.Equation.Internal.Reception.TimeTranslation.shiftPath t.val w).restrictHorizon hB
  have hWr : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p hU (hcU.isBounded.subset subset_closure) hp
      t.property.2 w0 (fun _ _ _ => 0) W :=
    (PParabolic.Equation.Internal.Reception.TimeTranslation.shift_solution (sub_pos.mpr hab) hw t.val).restrictHorizon t.property.2 hB
  obtain ⟨Q,zQ,dQ,hWQ,heQ,hQr,hQi⟩ := exists_later_bottom_homogeneous_witness_of_full_energy
    hn p hp D hD hbD a b hu hE hM hnorm U hU hcU hUD P hPr t
  have hnn : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure t.val b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, 0 ≤ Q.interior τ x := by
    apply raw_nonnegative_inner_path hQr
    exact (hboundU.mono fun _ h => h.1).filter_mono (ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (Subset.rfl : U ⊆ U)
      (Ioo_subset_Ioo t.property.1.le le_rfl)))
  have hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure U, W (PParabolic.FunctionSpaces.Evolution.initialTime t.property.2) x ≤ Q (PParabolic.FunctionSpaces.Evolution.initialTime t.property.2) x := by
    rw [hWr.1,hQi]
    exact hord
  obtain ⟨zW,dW,hWW⟩ := hWr.2
  have horder := PParabolic.Regularity.Internal.LocalEnergy.Singular.zeroDirichlet_le_full_of_initial_le hp t.property.2 hWW hWQ heQ hnn hinit
  refine ⟨w0,w,hval,h0,hS0,hw,hall,?_,hi0,hiu,hmass⟩
  filter_upwards [hQr] with σ hσ
  filter_upwards [horder (PParabolic.FunctionSpaces.Evolution.Time.toClosed σ),hσ] with x hx hux
  exact hx.trans_eq hux

/-- The original full raw PDE yields the literal singular slice lower bound,
with structural constants uniform before every cylinder and source datum. -/
private theorem exists_full_energy_slice_lower_constants (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ cStar c : ℝ, 0 < cStar ∧ 0 < c ∧
    ∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D), Bornology.IsBounded D →
    ∀ (a b M : ℝ), a < b → ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u G → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G → 0 ≤ M →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y ∧ u y ≤ M) →
    ∀ (R : ℝ), 0 < R → closure (PParabolic.euclideanBall (n := n) (6*R)) ⊆ D →
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      0 < (∫ x in PParabolic.euclideanBall R, u (x,t.val)) →
      ∀ᵐ σ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure t.val b,
        σ.val-t.val ≤ cStar*R^(p.val-(n:ℝ)*(2-p.val))*(∫ x in PParabolic.euclideanBall R, u (x,t.val))^(2-p.val) →
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          c*((σ.val-t.val)/R^p.val)^(1/(2-p.val)) ≤ u (x,σ.val) := by
  obtain ⟨cStar,c,hcStar,hc,hlower⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.exists_energy_lower_constants n hn p hpLow hpHigh
  refine ⟨cStar,c,hcStar,hc,?_⟩
  intro D hD hbD a b M hab u G hu hE hM hbound R hR hUD
  let hp := PParabolic.Regularity.LocalEnergy.Singular.Lower.embedding_threshold n hn p hpLow
  have hSU : PParabolic.euclideanBall (n := n) R ⊆ PParabolic.euclideanBall (6*R) := by
    intro x hx
    change PParabolic.spatialLength x < 6*R
    linarith only [show PParabolic.spatialLength x < R from hx,hR]
  have hgood := full_energy_ae_ordered_elapsed_evolution hn p hp D hD hbD a b hab hu hE hM hbound
    (PParabolic.euclideanBall (6*R)) (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _).isCompact_closure
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall (mul_pos (by norm_num) hR)) hUD
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet hSU
  filter_upwards [hgood] with t ht
  obtain ⟨w0,w,_hval,h0,hs,hw,_hb,hord,_hi0,_hiu,hmass⟩ := ht
  have hmass0 : (∫ x in PParabolic.euclideanBall R, w0 x) = ∫ x in PParabolic.euclideanBall R, u (x,t.val) := by
    have he := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.restricted_supported_datum_mass (PParabolic.euclideanBall (6*R)) (PParabolic.euclideanBall R)
      (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet hSU w0 (w0 : PParabolic.Space n → ℝ) EventuallyEq.rfl hs
    exact he.symm.trans hmass
  intro hpos
  have hpos0 : 0 < ∫ x in PParabolic.euclideanBall R, w0 x := hmass0.symm ▸ hpos
  filter_upwards [hord] with σ hσ
  intro hclock
  let τ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 (b-a) := ⟨σ.val-t.val,sub_nonneg.mpr σ.property.1.le,
    by linarith only [σ.property.2,t.property.1]⟩
  have hτ : 0 < τ.val := sub_pos.mpr σ.property.1
  have hclock0 : τ.val ≤ cStar*R^(p.val-(n:ℝ)*(2-p.val))*(∫ x in PParabolic.euclideanBall R, w0 x)^(2-p.val) := by
    rw [hmass0]
    exact hclock
  have he := hlower R (b-a) M hR (sub_pos.mpr hab) w0 w h0 hs hw hpos0 τ hτ hclock0
  have hae : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      essInf (fun x => (w τ x : EReal)) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ≤ (w τ x : EReal) := ae_essInf_le
  have ho : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), w τ x ≤ u (x,σ.val) :=
    hσ.filter_mono (ae_mono (Measure.restrict_mono hSU le_rfl))
  filter_upwards [hae,ho] with x hx hox
  exact (EReal.coe_le_coe_iff.mp (he.trans hx)).trans hox

/-- Constant shifts preserve genuine full raw energy on a bounded cylinder. -/
private theorem full_energy_add_constant {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) {a b : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (k : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (fun y => u y+k) G := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    dsimp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
    infer_instance
  refine ⟨h.value_memLp.add (memLp_const k),h.gradient_memLp,?_⟩
  filter_upwards [h.weakGradient,PParabolic.Analysis.Internal.ae_memLp_sections p h.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p h.gradient_memLp] with t ht hut hGt
  simpa only [add_zero] using PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p hut (memLp_const k)
    (fun i => hGt.eval_piLp i) (fun _ => memLp_const (0 : ℝ))
    ht (PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D k)

/-- Negation retains the actual full-energy gradient and homogeneous equation. -/
private theorem full_energy_solution_neg {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {a b : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u G) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b (fun y => -u y) (fun y => -G y) := by
  refine ⟨(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hE)))),?_⟩
  intro φ
  have he : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => -u y) (fun y => -G y) φ.val =
      fun y => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := by
    funext y
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Equation.Internal.Evolution.pFlux_neg,inner_neg_left]
    ring
  rw [he,integral_neg,h.equation φ,neg_zero]

/-- A strictly smaller Euclidean ball has closure in the larger Euclidean ball. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.closure_euclideanBall_subset_of_lt {n : ℕ} {r R : ℝ} (hrR : r < R) :
    closure (PParabolic.euclideanBall (n := n) r) ⊆ PParabolic.euclideanBall R := by
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hs : closure (PParabolic.euclideanBall (n := n) r) ⊆ {x | PParabolic.spatialLength x ≤ r} :=
    closure_minimal (fun x hx => (show PParabolic.spatialLength x < r from hx).le) (isClosed_le hc continuous_const)
  intro x hx
  exact (hs hx).trans_lt hrR

/-- Joint membership turns the actual interior-time slice bound into a raw
product-measure bound, without a measurability assumption on a nested Lp field. -/
private theorem ae_lower_of_time_slices {n : ℕ} {D : Set (PParabolic.Space n)} {a b L : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {r : ℝ≥0∞} (hu : MemLp u r (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, L ≤ u (x,t.val)) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, L ≤ u y := by
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp
  exact PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections aestronglyMeasurable_const
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr hu).aestronglyMeasurable hs

/-- The actual unit-ball mass alternative and the two original affine PDEs
give structural oscillation decay on the whole open second-half receiver. -/
private theorem exists_normalized_singular_oscillation_constants (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < 1 ∧
    ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall 8) 0 K v G →
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall 8) 0 K v G →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 8) 0 K, 0 ≤ v y ∧ v y ≤ 1) →
      ∃ l : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) (K/2) K, l ≤ v y ∧ v y ≤ l+θ := by
  obtain ⟨cStar,c,hcStar,hc,hlower⟩ := exists_full_energy_slice_lower_constants n hn p hpLow hpHigh
  let μ := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) 1)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall 1).measure_lt_top.ne
  let β := μ.real univ
  have hμ : μ ≠ 0 := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.spatialMeasure_ball_ne_zero (by norm_num : (0:ℝ)<1)
  have hβ : 0 < β := ENNReal.toReal_pos (fun hz => hμ (Measure.measure_univ_eq_zero.mp hz)) (measure_ne_top μ univ)
  let K := cStar*(β/2)^(2-p.val)/2
  have hK : 0 < K := div_pos (mul_pos hcStar (Real.rpow_pos_of_pos (half_pos hβ) _)) (by norm_num)
  let ε := min (1/2 : ℝ) (c*(K/4)^(1/(2-p.val)))
  have hε : 0 < ε := lt_min (by norm_num) (mul_pos hc (Real.rpow_pos_of_pos (by linarith only [hK]) _))
  have hεhalf : ε ≤ 1/2 := min_le_left _ _
  refine ⟨K,1-ε,hK,by linarith only [hεhalf],sub_lt_self 1 hε,?_⟩
  intro v G hv hE h01
  let w := fun y => 1-v y
  have hw : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall 8) 0 K w (fun y => -G y) := by
    simpa only [w,sub_eq_add_neg,add_comm] using (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.add_const (h := (full_energy_solution_neg hv hE)) 1)
  have hEw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall 8) 0 K w (fun y => -G y) := by
    simpa only [w,sub_eq_add_neg,add_comm] using full_energy_add_constant
      (PParabolic.Analysis.isOpen_euclideanBall 8) (PParabolic.Analysis.isBounded_euclideanBall 8) (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hE)) 1
  have hw01 : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 8) 0 K, 0 ≤ w y ∧ w y ≤ 1 := by
    filter_upwards [h01] with y hy
    exact ⟨sub_nonneg.mpr hy.2,sub_le_self 1 hy.1⟩
  have h61 : closure (PParabolic.euclideanBall (n := n) (6*1)) ⊆ PParabolic.euclideanBall 8 :=
    PParabolic.Regularity.Internal.LocalEnergy.closure_euclideanBall_subset_of_lt (by norm_num)
  have hvl := hlower (PParabolic.euclideanBall 8) (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _)
    0 K 1 hK v G hv hE zero_le_one h01 1 (by norm_num) h61
  have hwl := hlower (PParabolic.euclideanBall 8) (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _)
    0 K 1 hK w (fun y => -G y) hw hEw zero_le_one hw01 1 (by norm_num) h61
  have h18 : PParabolic.euclideanBall (n := n) 1 ⊆ PParabolic.euclideanBall 8 :=
    fun x hx => (show PParabolic.spatialLength x < (1:ℝ) from hx).trans (by norm_num)
  have hmass := energy_slice_mass_alternative p (PParabolic.euclideanBall 1) (PParabolic.Analysis.isBounded_euclideanBall 1)
    0 K 0 1 v G ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) h18 (Subset.rfl : Ioo 0 K ⊆ Ioo 0 K)))
  simp only [sub_zero,one_mul] at hmass
  have hm : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 K,
      β/2 ≤ ∫ x in PParabolic.euclideanBall 1, v (x,t.val) ∨ β/2 ≤ ∫ x in PParabolic.euclideanBall 1, w (x,t.val) :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp hmass
  have hquarter : K/4 ≤ K := by linarith only [hK]
  have hq := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion (b := 0) (T := K)
    (a := 0) (c := K/4) le_rfl hquarter
  have htn : PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (K/4) ≠ 0 := by
    intro hz
    have hu0 : PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (K/4) univ = 0 := by rw [hz]; rfl
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ,Real.volume_Ioo] at hu0
    exact (ENNReal.ofReal_ne_zero_iff.mpr (by linarith only [hK])) hu0
  let : NeZero (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 (K/4)) := ⟨htn⟩
  obtain ⟨τ,hvτ,hwτ,hmτ⟩ := ((hq.ae hvl).and ((hq.ae hwl).and (hq.ae hm))).exists
  let t := PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion (b := 0) (T := K) le_rfl hquarter τ
  have htquarter : t.val < K/4 := τ.property.2
  have hthalf : t.val ≤ K/2 := by linarith only [htquarter,hK]
  have hμrec : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) (K/2) K ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 8) 0 K :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono h18 (Ioo_subset_Ioo (by linarith only [hK]) le_rfl)
  have hbase := h01.filter_mono (ae_mono hμrec)
  have hclock (mass : ℝ) (hmass : β/2 ≤ mass) (σ : PParabolic.FunctionSpaces.Evolution.Time t.val K) :
      σ.val-t.val ≤ cStar*1^(p.val-(n:ℝ)*(2-p.val))*mass^(2-p.val) := by
    have hmPow := Real.rpow_le_rpow (half_pos hβ).le hmass (sub_pos.mpr hpHigh).le
    have hKclock : K ≤ cStar*(β/2)^(2-p.val) := by
      dsimp only [K]
      linarith only [show 0 < cStar*(β/2)^(2-p.val) from mul_pos hcStar (Real.rpow_pos_of_pos (half_pos hβ) _)]
    rw [Real.one_rpow,mul_one]
    exact (show σ.val-t.val ≤ K by linarith only [σ.property.2,t.property.1]).trans
      (hKclock.trans (mul_le_mul_of_nonneg_left hmPow hcStar.le))
  have hheight (σ : PParabolic.FunctionSpaces.Evolution.Time (K/2) K) : ε ≤ c*((σ.val-t.val)/1^p.val)^(1/(2-p.val)) := by
    have hd : 0 ≤ 1/(2-p.val) := one_div_nonneg.mpr (sub_pos.mpr hpHigh).le
    have hgap : K/4 ≤ σ.val-t.val := by linarith only [σ.property.1,htquarter]
    rw [Real.one_rpow,div_one]
    exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith only [hK]) hgap hd) hc.le)
  have hrecv := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion (b := t.val) (T := K)
    (a := K/2) (c := K) hthalf le_rfl
  rcases hmτ with hmv | hmw
  · have hl := hvτ ((half_pos hβ).trans_le hmv)
    have hlrec := hrecv.ae hl
    have hsec : ∀ᵐ σ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (K/2) K, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1), ε ≤ v (x,σ.val) := by
      filter_upwards [hlrec] with σ hσ
      exact (hσ (hclock _ hmv _)).mono fun _ hx => (hheight σ).trans hx
    have hvlo := ae_lower_of_time_slices (hE.value_memLp.mono_measure hμrec) hsec
    refine ⟨ε,?_⟩
    filter_upwards [hbase,hvlo] with y hy hyl
    exact ⟨hyl,by linarith only [hy.2]⟩
  · have hl := hwτ ((half_pos hβ).trans_le hmw)
    have hlrec := hrecv.ae hl
    have hsec : ∀ᵐ σ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (K/2) K, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1), ε ≤ w (x,σ.val) := by
      filter_upwards [hlrec] with σ hσ
      exact (hσ (hclock _ hmw _)).mono fun _ hx => (hheight σ).trans hx
    have hwlo := ae_lower_of_time_slices (hEw.value_memLp.mono_measure hμrec) hsec
    refine ⟨0,?_⟩
    filter_upwards [hbase,hwlo] with y hy hyl
    exact ⟨hy.1,by dsimp only [w] at hyl; linarith only [hyl]⟩

/-- The original bounded solution on its closed physical cylinder produces the
actual normalized raw equation, full energy and unit interval bound. -/
private theorem normalized_bounded_original_solution {n : ℕ} (p : PParabolic.Exponent)
    (K : ℝ) (hK : 0 < K) (x0 : PParabolic.Space n) (R s m M : ℝ) (hR : 0 < R) (hmM : m < M)
    (Ω : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hQ : closure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (8*R)) ×ˢ Icc s (s+K*(M-m)^(2-p.val)*R^p.val) ⊆ Ω)
    (hu : PParabolic.IsWeakSolution p Ω u)
    (hb : ∀ᵐ y ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (8*R) ×ˢ Ioo s (s+K*(M-m)^(2-p.val)*R^p.val)),
      m ≤ u y ∧ u y ≤ M) :
    let T := (M-m)^(2-p.val)*R^p.val
    let v := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 s R T (M-m) (fun y => u y-m)
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall 8) 0 K v G ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall 8) 0 K v G ∧
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 8) 0 K, 0 ≤ v y ∧ v y ≤ 1 := by
  let ω := M-m
  have hω : 0 < ω := sub_pos.mpr hmM
  let T := ω^(2-p.val)*R^p.val
  have hT : 0 < T := mul_pos (Real.rpow_pos_of_pos hω _) (Real.rpow_pos_of_pos hR _)
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (8*R)
  let top := s+K*ω^(2-p.val)*R^p.val
  have htop : top = s+T*K := by dsimp only [top,T]; ring
  have hst : s < top := by rw [htop]; exact lt_add_of_pos_right s (mul_pos hT hK)
  have hD : IsOpen D := PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 _
  have hbD : Bornology.IsBounded D := PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x0 _
  obtain ⟨G,hE,H⟩ := exists_inner_full_solution p Ω u hu D hD hbD.isCompact_closure s top hst hQ
  have hEs : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s top (fun y => u y-m) G := by
    simpa only [sub_eq_add_neg] using full_energy_add_constant hD hbD hE (-m)
  have Hs : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D s top (fun y => u y-m) G := by
    simpa only [sub_eq_add_neg] using (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.add_const (h := H) (-m))
  have hscale : T*ω^(p.val-2)/R^p.val = 1 := by
    have hc : ω^(2-p.val)*ω^(p.val-2) = 1 := by
      rw [← Real.rpow_add hω,show (2-p.val)+(p.val-2) = 0 by ring,Real.rpow_zero]
    calc
      _ = (ω^(2-p.val)*ω^(p.val-2))*R^p.val/R^p.val := by dsimp only [T]; ring
      _ = 1 := by rw [hc,one_mul,div_self (Real.rpow_pos_of_pos hR _).ne']
  have hdomain : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D = PParabolic.euclideanBall 8 := by
    dsimp only [D]
    rw [mul_comm (8:ℝ) R]
    exact PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR 8
  have htime : (top-s)/T = K := by
    rw [htop,add_sub_cancel_left,mul_div_cancel_left₀ _ hT.ne']
  let v := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 s R T ω (fun y => u y-m)
  let Gn := PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 s R T ω G
  have Hn := PParabolic.Equation.Internal.LocalEnergy.Scaling.isLocalWeakSolution_scaled hD Hs x0 s hR hT hω hscale
  change PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) ((s-s)/T) ((top-s)/T) v Gn at Hn
  rw [hdomain,sub_self,zero_div,htime] at Hn
  have hEn := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasEnergyOn_scaled hEs x0 s hR hT hω
  change PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) ((s-s)/T) ((top-s)/T) v Gn at hEn
  rw [hdomain,sub_self,zero_div,htime] at hEn
  have hbr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s top, m ≤ u y ∧ u y ≤ M := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hb
  have hbn := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff x0 s hR hT D (Ioo s top)
    (fun y => m ≤ u y ∧ u y ≤ M)).mpr hbr
  rw [hdomain,PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv s hT,sub_self,zero_div,htime] at hbn
  refine ⟨Gn,Hn,hEn,?_⟩
  filter_upwards [hbn] with y hy
  have hv : v y = (u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 s R T y)-m)/ω := by
    dsimp only [v,PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime]
    ring
  change 0 ≤ v y ∧ v y ≤ 1
  rw [hv]
  exact ⟨div_nonneg (sub_nonneg.mpr hy.1) hω.le,(div_le_one hω).mpr (by dsimp only [ω]; linarith only [hy.2])⟩

/-- The final composition has no Lebesgue-bottom premise and has an open receiver. -/
private theorem singular_oscillation_without_good_bottom {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < 1 ∧
    ∀ (x0 : PParabolic.Space n) (R s m M : ℝ), 0 < R → m < M →
    ∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ), IsOpen U →
      (closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 8*R} ×ˢ
        Icc s (s+K*(M-m)^(2-p.val)*R^p.val)) ⊆ U →
      PParabolic.IsWeakSolution p U u →
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < 8*R} ×ˢ
          Ioo s (s+K*(M-m)^(2-p.val)*R^p.val)), m ≤ u z ∧ u z ≤ M) →
      ∃ l : ℝ, ∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < R} ×ˢ
          Ioo (s+K*(M-m)^(2-p.val)*R^p.val/2) (s+K*(M-m)^(2-p.val)*R^p.val)),
        l ≤ u z ∧ u z ≤ l+θ*(M-m) := by
  obtain ⟨K,θ,hK,hθ,hθ1,hdecay⟩ := exists_normalized_singular_oscillation_constants n hn p hp hp2
  refine ⟨K,θ,hK,hθ,hθ1,?_⟩
  intro x0 R s m M hR hmM Ω u _hΩ hQ hu hb
  let ω := M-m
  have hω : 0 < ω := sub_pos.mpr hmM
  let T := ω^(2-p.val)*R^p.val
  have hT : 0 < T := mul_pos (Real.rpow_pos_of_pos hω _) (Real.rpow_pos_of_pos hR _)
  let v := PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 s R T ω (fun y => u y-m)
  obtain ⟨G,H,hE,h01⟩ := normalized_bounded_original_solution p K hK x0 R s m M hR hmM Ω u hQ hu hb
  obtain ⟨l,hl⟩ := hdecay v G H hE h01
  refine ⟨m+ω*l,?_⟩
  have hnorm : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) (K/2) K,
      m+ω*l ≤ u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 s R T y) ∧
      u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 s R T y) ≤ m+ω*l+θ*ω := by
    filter_upwards [hl] with y hy
    have he : ω*v y = u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 s R T y)-m := by
      change ω*(ω⁻¹*(u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 s R T y)-m)) = _
      rw [← mul_assoc,mul_inv_cancel₀ hω.ne',one_mul]
    have hlo := mul_le_mul_of_nonneg_left hy.1 hω.le
    have hhi := mul_le_mul_of_nonneg_left hy.2 hω.le
    constructor <;> nlinarith only [hlo,hhi,he]
  have hd : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R = PParabolic.euclideanBall 1 := by
    simpa only [mul_one] using PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR 1
  have htime1 : s+K*ω^(2-p.val)*R^p.val/2 = s+T*(K/2) := by dsimp only [T]; ring
  have htime2 : s+K*ω^(2-p.val)*R^p.val = s+T*K := by dsimp only [T]; ring
  change ∀ᵐ y ∂volume.restrict
    (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Ioo (s+K*ω^(2-p.val)*R^p.val/2) (s+K*ω^(2-p.val)*R^p.val)),
    m+ω*l ≤ u y ∧ u y ≤ m+ω*l+θ*ω
  rw [htime1,htime2,Measure.volume_eq_prod,← Measure.prod_restrict]
  apply (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff x0 s hR hT (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)
    (Ioo (s+T*(K/2)) (s+T*K)) (fun y => m+ω*l ≤ u y ∧ u y ≤ m+ω*l+θ*ω)).mp
  rw [hd,PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo s hT]
  exact hnorm
end Wiener.LocalEnergy
