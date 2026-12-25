/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Regularity.Comparison.RawResidualComparison
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
import PParabolic.FunctionSpaces.Sobolev.Replacement.Order.FullTruncation
import PParabolic.Equation.Evolution.TruncationDissipativity
import PParabolic.Equation.Evolution.MonotonicityPairings
import PParabolic.Existence.Reaction.HorizonRestriction
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Regularity.Singular.OscillationExhaustion
import PParabolic.Regularity.Singular.Lower.RawOrder
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate
open Wiener.Evolution Wiener.Replacement.Order

private theorem plateau_raw_path {n : ℕ} {D : Set (PParabolic.Space n)}
    {s S a c : ℝ} (hsa : s ≤ a) (hcS : c < S)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ t ∈ Ico s S,
      MemLp (fun x => v (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      Tendsto (fun τ => eLpNorm (fun x => v (x,τ)-v (x,t)) 2
        (PParabolic.FunctionSpaces.spatialMeasure D)) (𝓝[Ico s S] t) (𝓝 0)) :
    ∃ P : PParabolic.FunctionSpaces.Evolution.HPath D a c, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v (x,t.val) := by
  have ht (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : t.val ∈ Ico s S :=
    ⟨hsa.trans t.property.1, t.property.2.trans_lt hcS⟩
  let F := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c =>
    (hv t.val (ht t)).1.toLp (fun x => v (x,t.val))
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c => fun x => v (x,τ.val))
      (fun τ => (hv τ.val (ht τ)).1) (fun x => v (x,t.val)) (hv t.val (ht t)).1).mpr
    have hinc : Tendsto (fun τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c => τ.val) (𝓝 t) (𝓝[Ico s S] t.val) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨continuous_subtype_val.continuousAt, Eventually.of_forall ht⟩
    exact (hv t.val (ht t)).2.comp hinc
  exact ⟨⟨F,hF⟩, fun t => (hv t.val (ht t)).1.coeFn_toLp⟩

private theorem plateau_lateral_cutoff {n : ℕ} (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (a c b k : ℝ)
    (B : PParabolic.Space n × ℝ → ℝ) (hB : ContinuousOn B (closure D ×ˢ Icc a c))
    (hbd : ∀ x ∈ frontier D, ∀ t ∈ Icc a c, B (x,t) = b) (hk : k < b) :
    ∃ χ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ D ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ x ∈ D, ∀ t ∈ Icc a c, B (x,t) ≤ k → χ x = 1 := by
  let C := closure D ×ˢ Icc a c
  let K := C ∩ B ⁻¹' Iic k
  have hC : IsCompact C := hb.isCompact_closure.prod isCompact_Icc
  have hK : IsCompact K := hC.of_isClosed_subset
    (hB.preimage_isClosed_of_isClosed hC.isClosed isClosed_Iic) inter_subset_left
  have hKD : Prod.fst '' K ⊆ D := by
    rintro x ⟨y,hy,rfl⟩
    by_contra hx
    have hfront : y.1 ∈ frontier D := by
      rw [ho.frontier_eq]
      exact ⟨hy.1.1,hx⟩
    have he := hbd y.1 hfront y.2 hy.1.2
    have hh : B y ≤ k := hy.2
    rw [show y = (y.1,y.2) from rfl,he] at hh
    exact (not_le_of_gt hk) hh
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (hK.image continuous_fst) ho hKD
  refine ⟨χ,hχ,hcχ,hsχ,hχ01,?_⟩
  intro x hx t ht hhigh
  exact subset_of_mem_nhdsSet hχone ⟨(x,t),⟨⟨subset_closure hx,ht⟩,hhigh⟩,rfl⟩

private theorem plateau_constant_class {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D) (k : ℝ) :
    ∃ C : PParabolic.Sobolev p ho,
      ((C.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => k) ∧
      ((C.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0) := by
  obtain ⟨χ,hχ,hcχ,_hs,_hr,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    hb.isCompact_closure isOpen_univ (subset_univ (closure D))
  let φ := fun x => k*χ x
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.mul hχ
  have hcφ : HasCompactSupport φ := hcχ.mul_left
  let C := PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p ho φ hφ hcφ
  refine ⟨C,?_,?_⟩
  · filter_upwards [(PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p ho φ hφ hcφ).1,
      ae_restrict_mem ho.measurableSet] with x hx hxD
    exact hx.trans (by rw [show φ x = k*χ x from rfl,
      subset_of_mem_nhdsSet hχone (subset_closure hxD),mul_one])
  · filter_upwards [(PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p ho φ hφ hcφ).2,
      ae_restrict_mem ho.measurableSet] with x hx hxD
    rw [hx]
    have he : φ =ᶠ[𝓝 x] (fun _ => k) := by
      filter_upwards [eventually_nhdsSet_iff_forall.mp hχone x (subset_closure hxD)] with y hy
      change k*χ y = k
      rw [hy,mul_one]
    apply PiLp.ext
    intro i
    change fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
    rw [he.fderiv_eq,fderiv_const_apply,zero_apply]

private theorem plateau_full_restrictHorizon
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a c T : ℝ}
    {P : PParabolic.FunctionSpaces.Evolution.HPath D a T} {z : PParabolic.FunctionSpaces.Evolution.Time a T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time a T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d) (hcT : c ≤ T) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp (P.restrictHorizon hcT)
      (fun t => z (PParabolic.Existence.Evolution.horizonTimeInclusion hcT t))
      (fun t => d (PParabolic.Existence.Evolution.horizonTimeInclusion hcT t)) := by
  refine ⟨PParabolic.Existence.Internal.Evolution.memLp_horizonTimeInclusion hcT he.1,
    PParabolic.Existence.Internal.Evolution.memLp_horizonTimeInclusion hcT he.2.1,
    QuasiMeasurePreserving.ae
      (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion hcT) he.2.2.1,?_⟩
  exact PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative.restrictHorizon
    (he.2.1.integrable p.dual.q_one_lt.le) he.2.2.2 hcT

private theorem plateau_full_gradient_identification
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a c : ℝ}
    {P : PParabolic.FunctionSpaces.Evolution.HPath D a c} {z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G)
    (hPr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => G (x,t.val) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hgrad := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hE.weakGradient
  have hmem := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (PParabolic.Analysis.Internal.ae_memLp_sections p hE.gradient_memLp)
  filter_upwards [he.2.2.1,hPr,hgrad,hmem] with t ht hPt hwt hmt
  have hval : ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t.val) :=
    ht.trans hPt
  have hw := (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hwt) hval.symm (fun _ => EventuallyEq.rfl))
  have heq := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p ho
    (fun i => (Lp.memLp (z t).val.snd).eval_piLp i)
    (fun i => hmt.eval_piLp i) (z t).property hw
  filter_upwards [Filter.eventually_all.mpr heq] with x hx
  exact PiLp.ext (fun i => hx i)

/-- Comparison with a moving supersolution whose lateral value is the plateau.
Only the original full-energy paths enter the temporal chain. -/
private theorem plateau_barrier_order
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {s c b : ℝ} (hsc : s < c)
    (B V : PParabolic.Space n × ℝ → ℝ) (GB GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hrawB : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo s c) B GB)
    (hrawV : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo s c) V GV)
    (hEB : ∀ a, s < a → a < c → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c B GB)
    (hEV : ∀ a, s < a → a < c → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c V GV)
    (hpathsB : ∀ a, s < a → a < c →
      ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
        (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d ∧
        ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
          (P τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => B (x,τ.val))
    (hpathsV : ∀ a, s < a → a < c →
      ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
        (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d ∧
        ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
          (P.interior τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,τ.val))
    (hBC : ContinuousOn B (closure D ×ˢ Ioc s c))
    (hbd : ∀ x ∈ frontier D, ∀ τ ∈ Ioc s c, B (x,τ) = b)
    (hBpos : ∀ x ∈ D, ∀ τ ∈ Ioc s c, 0 ≤ B (x,τ))
    (hVpos : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c, 0 ≤ V y)
    (Q : PParabolic.FunctionSpaces.Evolution.HPath D s c)
    (hQ : ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime s c,
      (Q τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,τ.val))
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, b ≤ V (x,s)) :
    ∀ t ∈ Ioc s c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, b-B (x,t) ≤ V (x,t) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  intro t ht
  have hdelta : ∀ δ : ℝ, 0 < δ → ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      b-δ ≤ B (x,t)+V (x,t) := by
    intro δ hδ
    let k := b-δ
    let q : PParabolic.FunctionSpaces.ValueLp D := -(Lp.const 2 (PParabolic.FunctionSpaces.spatialMeasure D) k)
    have hq : (q : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => -k := by
      filter_upwards [Lp.coeFn_neg (Lp.const 2 (PParabolic.FunctionSpaces.spatialMeasure D) k),
        Lp.coeFn_const 2 (PParabolic.FunctionSpaces.spatialMeasure D) k] with x hx hc
      simp only [Pi.neg_apply, Function.const_apply] at hx hc
      exact hx.trans (congrArg Neg.neg hc)
    obtain ⟨C,hCv,hCg⟩ := plateau_constant_class p ho hb k
    let a0 := (s+t)/2
    have ha0 : s < a0 := by dsimp only [a0]; linarith only [ht.1]
    have ha0t : a0 < t := by dsimp only [a0]; linarith only [ht.1]
    have ha0c : a0 < c := ha0t.trans_le ht.2
    obtain ⟨P0,_z0,_d0,_he0,hP0⟩ := hpathsB a0 ha0 ha0c
    let tt : PParabolic.FunctionSpaces.Evolution.ClosedTime a0 c := ⟨t,ha0t.le,ht.2⟩
    let tq : PParabolic.FunctionSpaces.Evolution.ClosedTime s c := ⟨t,ht.1.le,ht.2⟩
    let E := PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-P0 tt-Q tq) q
    have hbound : ∀ a (ha : s < a) (hat : a < t),
        E ≤ (1/2 : ℝ)*‖Q ⟨a,ha.le,(hat.trans_le ht.2).le⟩-Q (PParabolic.FunctionSpaces.Evolution.initialTime hsc)‖^2 := by
      intro a ha hat
      have hac : a < c := hat.trans_le ht.2
      obtain ⟨P,zB,dB,heB,hP⟩ := hpathsB a ha hac
      obtain ⟨PV,zV,dV,heV,hPV⟩ := hpathsV a ha hac
      have hPVall : ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
          (PV τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,τ.val) := by
        have heq : PV = PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath Q ha.le le_rfl := by
          apply PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw hac PV _ hPV
          exact Eventually.of_forall fun τ => hQ ⟨τ.val,ha.le.trans τ.property.1.le,τ.property.2.le⟩
        intro τ
        rw [heq]
        exact hQ ⟨τ.val,ha.le.trans τ.property.1,τ.property.2⟩
      have hPB : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
          (P.interior τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => B (x,τ.val) :=
        Eventually.of_forall fun τ => hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ)
      have hGB := plateau_full_gradient_identification heB (hEB a ha hac) hPB
      have hGV := plateau_full_gradient_identification heV (hEV a ha hac) hPV
      let Z := fun τ => C-zB τ-zV τ
      have hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
        ((memLp_const C).sub heB.1).sub heV.1
      have hZv : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
          ((Z τ).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun x => ((-P-PV).interior τ-q) x := by
        filter_upwards [heB.2.2.1,heV.2.2.1] with τ hzb hzv
        filter_upwards [hCv,hzb,hzv,hq,
          Lp.coeFn_sub (C-zB τ).val.fst (zV τ).val.fst,
          Lp.coeFn_sub C.val.fst (zB τ).val.fst,
          Lp.coeFn_sub ((-P-PV).interior τ) q,
          Lp.coeFn_sub (-P.interior τ) (PV.interior τ),
          Lp.coeFn_neg (P.interior τ)] with x hcx hbx hvx hqx hs1 hs2 hs3 hs4 hn
        change (Z τ).val.fst x = (C-zB τ).val.fst x-(zV τ).val.fst x at hs1
        change (C-zB τ).val.fst x = C.val.fst x-(zB τ).val.fst x at hs2
        have hinter : (-P-PV).interior τ = -P.interior τ-PV.interior τ := by
          simp only [PParabolic.FunctionSpaces.Evolution.HPath.interior, ContinuousMap.sub_apply, ContinuousMap.neg_apply]
        rw [hinter] at hs3
        simp only [Pi.sub_apply, Pi.neg_apply] at hs3 hs4 hn
        rw [hinter,hs1,hs2,hcx,hbx,hvx,hs3,hs4,hn,hqx]
        ring
      have hZg : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
          ((Z τ).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
            fun x => -(zB τ).val.snd x-(zV τ).val.snd x := by
        apply Eventually.of_forall
        intro τ
        filter_upwards [hCg,Lp.coeFn_sub (C-zB τ).val.snd (zV τ).val.snd,
          Lp.coeFn_sub C.val.snd (zB τ).val.snd] with x hcx hs1 hs2
        change (Z τ).val.snd x = (C-zB τ).val.snd x-(zV τ).val.snd x at hs1
        change (C-zB τ).val.snd x = C.val.snd x-(zB τ).val.snd x at hs2
        rw [hs1,hs2,hcx,zero_sub]
      obtain ⟨χ,hχ,hcχ,hsχ,_hχ01,hone⟩ := plateau_lateral_cutoff D ho hb a c b k B
        (hBC.mono (prod_mono subset_rfl (fun τ hτ => ⟨ha.trans_le hτ.1,hτ.2⟩)))
        (fun x hx τ hτ => hbd x hx τ ⟨ha.trans_le hτ.1,hτ.2⟩)
        (by dsimp only [k]; linarith only [hδ])
      have hposV : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ V (x,τ.val) :=
        PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections
          (hVpos.filter_mono (ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono subset_rfl
            (fun τ hτ => ⟨ha.trans hτ.1,hτ.2⟩)))))
      have hχone : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          0 < (Z τ).val.fst x → χ x = 1 := by
        filter_upwards [hZv,hPB,hPV,hposV] with τ hz hbτ hvτ hnonneg
        filter_upwards [hz,hbτ,hvτ,hnonneg,ae_restrict_mem ho.measurableSet,
          Lp.coeFn_sub ((-P-PV).interior τ) q,
          Lp.coeFn_sub (-P.interior τ) (PV.interior τ),
          Lp.coeFn_neg (P.interior τ),hq] with x hzx hbtx hvtx hx0 hxD hs1 hs2 hn hqx
        intro hhigh
        apply hone x hxD τ.val ⟨τ.property.1.le,τ.property.2.le⟩
        have hinter : (-P-PV).interior τ = -P.interior τ-PV.interior τ := by
          simp only [PParabolic.FunctionSpaces.Evolution.HPath.interior, ContinuousMap.sub_apply, ContinuousMap.neg_apply]
        rw [hinter] at hs1
        simp only [Pi.sub_apply, Pi.neg_apply] at hs1 hs2 hn
        rw [hzx,hinter,hs1,hs2,hn,hqx,hbtx,hvtx] at hhigh
        linarith only [hhigh,hx0]
      have hrestrict : D ×ˢ Ioo a c ⊆ D ×ˢ Ioo s c :=
        Set.prod_mono subset_rfl (fun τ hτ => ⟨ha.trans hτ.1, hτ.2⟩)
      have hrB := PParabolic.IsWeakSupersolutionWith.restrict_open hrawB hrestrict (ho.prod isOpen_Ioo)
      have hrV := PParabolic.IsWeakSupersolutionWith.restrict_open hrawV hrestrict (ho.prod isOpen_Ioo)
      have hmon := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_sum_energy_antitone hp hac heB heV hrB hrV
        (hEB a ha hac) (hEV a ha hac) hPB hPV hGB hGV q Z hZ hZv hZg
        χ (hχ.of_le (by simp)) hcχ hsχ hχone (PParabolic.FunctionSpaces.Evolution.initialTime hac)
        ⟨t,hat.le,ht.2⟩ hat.le
      have hPt : P ⟨t,hat.le,ht.2⟩ = P0 tt :=
        Lp.ext ((hP ⟨t,hat.le,ht.2⟩).trans (hP0 tt).symm)
      have hPVt : PV ⟨t,hat.le,ht.2⟩ = Q tq :=
        Lp.ext ((hPVall ⟨t,hat.le,ht.2⟩).trans (hQ tq).symm)
      change PParabolic.Analysis.Internal.Analysis.positivePartEnergy (-P ⟨t,hat.le,ht.2⟩-PV ⟨t,hat.le,ht.2⟩) q ≤ _ at hmon
      rw [hPt,hPVt] at hmon
      apply hmon.trans
      have hnorm : ‖Lp.posPart ((-P-PV) (PParabolic.FunctionSpaces.Evolution.initialTime hac)-q)‖ ≤
          ‖Q ⟨a,ha.le,hac.le⟩-Q (PParabolic.FunctionSpaces.Evolution.initialTime hsc)‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [Lp.coeFn_posPart ((-P-PV) (PParabolic.FunctionSpaces.Evolution.initialTime hac)-q),
          Lp.coeFn_sub ((-P-PV) (PParabolic.FunctionSpaces.Evolution.initialTime hac)) q,
          Lp.coeFn_sub (-P (PParabolic.FunctionSpaces.Evolution.initialTime hac)) (PV (PParabolic.FunctionSpaces.Evolution.initialTime hac)),
          Lp.coeFn_neg (P (PParabolic.FunctionSpaces.Evolution.initialTime hac)),hq,hP (PParabolic.FunctionSpaces.Evolution.initialTime hac),
          hPVall (PParabolic.FunctionSpaces.Evolution.initialTime hac), hQ ⟨a,ha.le,hac.le⟩,hQ (PParabolic.FunctionSpaces.Evolution.initialTime hsc),hi,
          Lp.coeFn_sub (Q ⟨a,ha.le,hac.le⟩) (Q (PParabolic.FunctionSpaces.Evolution.initialTime hsc)),
          ae_restrict_mem ho.measurableSet]
          with x hpos hs1 hs2 hn hqx hbax hvax hqax hqsx hix hdiff hxD
        have happ : (-P-PV) (PParabolic.FunctionSpaces.Evolution.initialTime hac) = -P (PParabolic.FunctionSpaces.Evolution.initialTime hac)-PV (PParabolic.FunctionSpaces.Evolution.initialTime hac) := by
          simp only [ContinuousMap.sub_apply, ContinuousMap.neg_apply]
        rw [happ] at hs1
        simp only [Pi.sub_apply, Pi.neg_apply] at hs1 hs2 hn hdiff
        rw [hpos,happ,hs1,hs2,hn,hqx,hbax,hvax,hdiff,hqax,hqsx,Real.norm_eq_abs,
          Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
        simp only [PParabolic.FunctionSpaces.Internal.Evolution.initialTime_val]
        have hB0 := hBpos x hxD a ⟨ha,hac.le⟩
        apply max_le _ (abs_nonneg _)
        have hh : k-B (x,a)-V (x,a) ≤ V (x,s)-V (x,a) := by
          dsimp only [k]
          linarith only [hix,hB0,hδ]
        have habs : V (x,s)-V (x,a) ≤ |V (x,a)-V (x,s)| := by
          rw [← neg_sub]
          exact neg_le_abs _
        linarith only [hh,habs]
      change (1/2 : ℝ)*‖Lp.posPart ((-P-PV) (PParabolic.FunctionSpaces.Evolution.initialTime hac)-q)‖^2 ≤ _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by norm_num)
    let aj := fun j : ℕ => s+(t-s)/((j:ℝ)+2)
    have haj (j : ℕ) : s < aj j := by
      dsimp only [aj]
      exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr ht.1) (by positivity))
    have hajt (j : ℕ) : aj j < t := by
      dsimp only [aj]
      have hden : 1 < (j:ℝ)+2 := by linarith only [show (0:ℝ) ≤ (j:ℝ) from Nat.cast_nonneg j]
      have hh := div_lt_self (sub_pos.mpr ht.1) hden
      linarith only [hh]
    have hajlim : Tendsto aj atTop (𝓝 s) := by
      have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      have hh' : Tendsto (fun j : ℕ => 1/((j:ℝ)+2)) atTop (𝓝 (0:ℝ)) := by
        have he : (fun j : ℕ => 1/((j:ℝ)+2)) =
            (fun j : ℕ => 1/((j:ℝ)+1)) ∘ (fun j : ℕ => j+1) := by
          funext j
          simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
          congr 1
          ring
        rw [he]
        exact hh
      simpa only [aj,div_eq_mul_inv,one_div,one_mul,mul_zero,add_zero] using
        ((tendsto_const_nhds (x := s)).add (hh'.const_mul (t-s)))
    let atime := fun j : ℕ => (⟨aj j,(haj j).le,((hajt j).trans_le ht.2).le⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime s c)
    have hatime : Tendsto atime atTop (𝓝 (PParabolic.FunctionSpaces.Evolution.initialTime hsc)) :=
      tendsto_subtype_rng.mpr hajlim
    have hlim : Tendsto (fun j => (1/2 : ℝ)*‖Q (atime j)-Q (PParabolic.FunctionSpaces.Evolution.initialTime hsc)‖^2)
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] using
        (((Q.continuous.tendsto _).comp hatime).sub_const (Q (PParabolic.FunctionSpaces.Evolution.initialTime hsc))).norm.pow 2 |>.const_mul (1/2 : ℝ)
    have hE0 : E = 0 := le_antisymm
      (ge_of_tendsto hlim (Eventually.of_forall fun j => hbound (aj j) (haj j) (hajt j)))
      (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
    have hle := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp hE0
    filter_upwards [hle,hP0 tt,hQ tq,hq,Lp.coeFn_sub (-P0 tt) (Q tq),
      Lp.coeFn_neg (P0 tt)] with x hx hbtx hvtx hqx hs hn
    change (-P0 tt-Q tq) x ≤ q x at hx
    simp only [Pi.sub_apply, Pi.neg_apply] at hs hn
    rw [hs,hn,hbtx,hvtx,hqx] at hx
    dsimp only [k] at hx
    linarith only [hx]
  have hseq := fun j : ℕ => hdelta (1/((j:ℝ)+1)) (by positivity)
  filter_upwards [ae_all_iff.mpr hseq] with x hx
  have hle : b ≤ B (x,t)+V (x,t) :=
    le_of_tendsto (by simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (Eventually.of_forall hx)
  linarith only [hle]

private theorem plateau_layer_comparison_data (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b R s : ℝ), 0 < b → 0 < R →
      let L := s+(R/2)^p.val/(K*b^(p.val-2))
      ∃ B : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s L)
          B (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B) ∧
        (∀ a c, s < a → a < c → c ≤ L →
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (n := n) R) a c B (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B)) ∧
        (∀ a c, s < a → a < c → c ≤ L →
          ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) a c)
            (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R))
            (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)),
            PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
              (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P z d ∧
            ∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
              (P τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => B (x,τ.val)) ∧
        ContinuousOn B (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Ioc s L) ∧
        (∀ x ∈ frontier (PParabolic.euclideanBall (n := n) R), ∀ t ∈ Ioc s L, B (x,t) = b) ∧
        (∀ x ∈ PParabolic.euclideanBall (n := n) R, ∀ t ∈ Ioc s L, 0 ≤ B (x,t)) ∧
        (∀ t ∈ Ioc s L, ∀ x : PParabolic.Space n,
          PParabolic.spatialLength x ≤ R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t → B (x,t) = 0) := by
  obtain ⟨K,_C,hK,_hC,_hscalar,hbuild⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_plateau_boundary_layer n hn p hp
  refine ⟨K,hK,?_⟩
  intro b R s hb hR
  let L := s+(R/2)^p.val/(K*b^(p.val-2))
  obtain ⟨_hlife,hlife,B,hagree,hraw,hbd,_hinitial,hzero,_hann,_hfront,hpaths⟩ :=
    hbuild b R s hb hR
  let F := fun y : PParabolic.Space n × ℝ =>
    b*(max (1-((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)^2) 0)^((p.val-1)/(p.val-2))
  have hgamma : 0 < (p.val-1)/(p.val-2) :=
    div_pos (by linarith only [hp]) (sub_pos.mpr hp)
  have hBF : ∀ y : PParabolic.Space n × ℝ, PParabolic.spatialLength y.1 ≤ R →
      y.2 ∈ Ioc s L → B y = F y := by
    intro y hyr hyt
    have hw := (hlife y.2 hyt.1).mpr hyt.2
    let yy : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerDomain (n := n) p.val K b s R :=
      ⟨y,hp,hK,hb,hR,hyr,hyt.1,hw⟩
    have he := hagree yy
    change B y = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayer p.val K b s R yy at he
    rw [he]
    unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayer
    split_ifs with ha
    · exact (congrArg (fun r : ℝ => b*r)
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_active (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb hyt.1)
          (sub_nonneg.mpr hyr) (by linarith only [ha]))).symm
    · dsimp only [F]
      rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_zero hgamma (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb hyt.1)
        (by linarith only [le_of_not_gt ha]),mul_zero]
  have hclosure : closure (PParabolic.euclideanBall (n := n) R) ⊆ {x | PParabolic.spatialLength x ≤ R} := by
    apply closure_minimal (fun x hx => (show PParabolic.spatialLength x < R from hx).le)
    have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact isClosed_le hlen continuous_const
  have hFC : ∀ y : PParabolic.Space n × ℝ, y.2 ∈ Ioc s L → ContDiffAt ℝ 1 F y := by
    intro y hy
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_layer_formula hp hK hb hy.1
      (by linarith only [(hlife y.2 hy.1).mpr hy.2,hR]) y.1
  have hBC : ContinuousOn B (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Ioc s L) := by
    apply (show ContinuousOn F (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Ioc s L) from
      fun y hy => (hFC y hy.2).continuousAt.continuousWithinAt).congr
    intro y hy
    exact hBF y (hclosure hy.1) hy.2
  refine ⟨B,hraw,?_,?_,hBC,?_,?_,hzero⟩
  · intro a c hsa hac hcL
    let U : Set (PParabolic.Space n × ℝ) :=
      {y | s < y.2 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < R}
    have hwcont : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).rpow_const
        (fun _ => Or.inr (one_div_pos.mpr p.pos).le)
    have hU : IsOpen U :=
      (isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (hwcont.comp continuous_snd) continuous_const)
    have hFE := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.local_contDiff_hasEnergyOnOpen p U hU F
      (fun y hy => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_layer_formula hp hK hb hy.1 hy.2 y.1)
    have hsub : closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc a c ⊆ U := by
      intro y hy
      have hst : s < y.2 := hsa.trans_le hy.2.1
      exact ⟨hst,by linarith only [(hlife y.2 hst).mpr (hy.2.2.trans hcL),hR]⟩
    have he := hFE.2.2 (PParabolic.euclideanBall (n := n) R) (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R).isCompact_closure a c hac hsub
    have hm : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) R) a c,
        y ∈ PParabolic.euclideanBall R ×ˢ Ioo a c := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      exact ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo).measurableSet
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := he))
    · filter_upwards [hm] with y hy
      exact (hBF y hy.1.le ⟨hsa.trans hy.2.1,hy.2.2.le.trans hcL⟩).symm
    · filter_upwards [hm] with y hy
      have hopen : IsOpen (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s L) :=
        (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
      have heq : B =ᶠ[𝓝 y] F := by
        filter_upwards [hopen.mem_nhds
          (show y ∈ PParabolic.euclideanBall (n := n) R ×ˢ Ioo s L from
            ⟨hy.1,hsa.trans hy.2.1,hy.2.2.trans_le hcL⟩)] with z hz
        exact hBF z hz.1.le ⟨hz.2.1,hz.2.2.le⟩
      unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
      rw [heq.fderiv_eq]
  · intro a c hsa hac hcL
    have haL : a < L := hac.trans_le hcL
    obtain ⟨P,hP,z,d,he⟩ := hpaths a hsa haL
    exact ⟨P.restrictHorizon hcL,fun τ => z (PParabolic.Existence.Evolution.horizonTimeInclusion hcL τ),
      fun τ => d (PParabolic.Existence.Evolution.horizonTimeInclusion hcL τ),plateau_full_restrictHorizon he hcL,
      fun τ => hP (PParabolic.Existence.Internal.Evolution.horizonClosedTimeInclusion hcL τ)⟩
  · intro x hx t ht
    have hxr : PParabolic.spatialLength x = R := by
      rw [(PParabolic.Analysis.isOpen_euclideanBall (n := n) R).frontier_eq] at hx
      exact le_antisymm (hclosure hx.1) (le_of_not_gt hx.2)
    exact hbd t ht x hxr
  · intro x hx t ht
    rw [hBF (x,t) hx.le ht]
    exact mul_nonneg hb.le (Real.rpow_nonneg (le_max_right _ _) _)

local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_plateau_persistence_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ kappa0 : ℝ, 0 < kappa0 ∧
    (∀ (R s S b0 : ℝ), 0 < R → 0 < b0 → s < S →
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S) v G →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        (PParabolic.euclideanBall (n := n) R) s S v G →
      coldLocalL2Path (PParabolic.euclideanBall (n := n) R) s S v →
      (∃ L : ℝ, ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S),
        0 ≤ v z ∧ v z ≤ L) →
      (∀ r : ℝ, 0 < r → r < R →
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), b0 ≤ v (x,s)) →
      let stop := min S (s+kappa0*b0^(2-p.val)*R^p.val)
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s stop), b0 ≤ v z) ∧
      (∀ t ∈ Ico s S, t ≤ stop →
        ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) (R/2)), b0 ≤ v (x,t)) ∧
      (∀ z : PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S,
        z.val ∈ PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s stop →
        (b0 : EReal) ≤ PParabolic.essLiminf (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S) v z)) := by
  obtain ⟨K,hK,hbuild⟩ := Wiener.LocalEnergy.Degenerate.plateau_layer_comparison_data n hn p hp
  let κ : ℝ := 1/((4:ℝ)^p.val*K)
  have hfour : 0 < (4:ℝ)^p.val := Real.rpow_pos_of_pos (by norm_num) _
  have hκ : 0 < κ := div_pos zero_lt_one (mul_pos hfour hK)
  refine ⟨κ,hκ,?_⟩
  intro R s S b0 hR hb hsS v G hv hpaths hL2 hbounded hinit
  rcases hbounded with ⟨_M,hbound⟩
  have hvnonneg := hbound.mono (fun _ hx => hx.1)
  let r := 3*R/4
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrR : r < R := by dsimp only [r]; linarith only [hR]
  have hhalf : R/2 < r := by dsimp only [r]; linarith only [hR]
  let D := PParabolic.euclideanBall (n := n) r
  have ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall r
  have hDb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall r
  have hDc : IsCompact (closure D) := hDb.isCompact_closure
  have hDA : closure D ⊆ PParabolic.euclideanBall (n := n) R :=
    PParabolic.Regularity.Internal.LocalEnergy.closure_euclideanBall_subset_of_lt hrR
  have hsmall : PParabolic.euclideanBall (n := n) (R/2) ⊆ D := fun _ hx => hx.trans hhalf
  let L := s+(r/2)^p.val/(K*b0^(p.val-2))
  let τ := s+κ*b0^(2-p.val)*R^p.val
  let stop := min S τ
  have hcpos : 0 < K*b0^(p.val-2) := mul_pos hK (Real.rpow_pos_of_pos hb _)
  have hbexp : b0^(p.val-2)*b0^(2-p.val) = 1 := by
    rw [← Real.rpow_add hb,show p.val-2+(2-p.val)=0 by ring,Real.rpow_zero]
  have hclock : K*b0^(p.val-2)*(κ*b0^(2-p.val)*R^p.val) = (R/4)^p.val := by
    calc
      _ = (K*κ)*(b0^(p.val-2)*b0^(2-p.val))*R^p.val := by ring
      _ = R^p.val/(4:ℝ)^p.val := by
        rw [hbexp,mul_one]
        dsimp only [κ]
        field_simp
      _ = _ := (Real.div_rpow hR.le (by norm_num : (0:ℝ) ≤ 4) p.val).symm
  have hclockdiv : κ*b0^(2-p.val)*R^p.val = (R/4)^p.val/(K*b0^(p.val-2)) :=
    (eq_div_iff hcpos.ne').mpr (by simpa only [mul_comm] using hclock)
  have hτL : τ < L := by
    have hrad : R/4 < r/2 := by dsimp only [r]; linarith only [hR]
    have hpowers := Real.rpow_lt_rpow (by positivity : 0 ≤ R/4) hrad p.pos
    have hh := (div_lt_div_iff_of_pos_right hcpos).mpr hpowers
    dsimp only [τ,L]
    rw [hclockdiv]
    linarith only [hh]
  have hτs : s < τ := by
    dsimp only [τ]
    exact lt_add_of_pos_right _ (mul_pos (mul_pos hκ (Real.rpow_pos_of_pos hb _))
      (Real.rpow_pos_of_pos hR _))
  have hstop : s < stop := lt_min hsS hτs
  obtain ⟨B,hrawB,hEB,hPB,hBC,hbd,hBpos,hzero⟩ := hbuild b0 r s hb hr
  have hwidth : ∀ t, s < t → t ≤ τ → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b0 s t ≤ R/4 := by
    intro t hst htτ
    have hbase : K*b0^(p.val-2)*(t-s) ≤ (R/4)^p.val := by
      rw [← hclock]
      apply mul_le_mul_of_nonneg_left _ hcpos.le
      dsimp only [τ] at htτ
      linarith only [htτ]
    calc
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b0 s t = (K*b0^(p.val-2)*(t-s))^(1/p.val) := rfl
      _ ≤ ((R/4)^p.val)^(1/p.val) :=
        Real.rpow_le_rpow (mul_nonneg hcpos.le (sub_pos.mpr hst).le) hbase
          (one_div_nonneg.mpr p.pos.le)
      _ = R/4 := by rw [one_div,Real.rpow_rpow_inv (by positivity) p.pos.ne']
  have hslices : ∀ t ∈ Ico s S, t ≤ stop →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) (R/2)), b0 ≤ v (x,t) := by
    intro t ht htstop
    rcases eq_or_lt_of_le ht.1 with heq | hst
    · subst t
      exact hinit (R/2) (by positivity) (by linarith only [hR])
    have htL : t < L := (htstop.trans (min_le_right S τ)).trans_lt hτL
    let c := (t+min S L)/2
    have htc : t < c := by
      dsimp only [c]
      linarith only [lt_min ht.2 htL]
    have hcmin : c < min S L := by
      dsimp only [c]
      linarith only [lt_min ht.2 htL]
    have hcS : c < S := hcmin.trans_le (min_le_left _ _)
    have hcL : c < L := hcmin.trans_le (min_le_right _ _)
    have hsc : s < c := hst.trans htc
    obtain ⟨Q,hQ⟩ := Wiener.LocalEnergy.Degenerate.plateau_raw_path (D := D) le_rfl hcS v
      (hL2 D ho hDc hDA)
    have hrawV : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo s c) v G :=
      PParabolic.IsWeakSupersolutionWith.restrict_open hv
        (prod_mono (subset_closure.trans hDA) (fun _ hy => ⟨hy.1,hy.2.trans hcS⟩))
        (ho.prod isOpen_Ioo)
    have hrawBc : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo s c) B
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B) :=
      PParabolic.IsWeakSupersolutionWith.restrict_open hrawB
        (prod_mono subset_rfl (fun _ hy => ⟨hy.1,hy.2.trans hcL⟩)) (ho.prod isOpen_Ioo)
    have hEV : ∀ a, s < a → a < c → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c v G := by
      intro a ha hac
      apply hv.1.2.2 D ho hDc a c hac
      exact fun y hy => ⟨hDA hy.1,ha.trans_le hy.2.1,hy.2.2.trans_lt hcS⟩
    have hpathsV : ∀ a, s < a → a < c →
        ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
          (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hDb),
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hDb (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P z d ∧
          ∀ᵐ u ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
            (P.interior u : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => v (x,u.val) := by
      intro a ha hac
      obtain ⟨P,z,d,he,hshare⟩ := hpaths D ho hDb hDc hDA a c ha hac hcS
      exact ⟨P,z,d,he,hshare.mono (fun _ hu => hu.1.symm)⟩
    have hnonneg : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D s c, 0 ≤ v y := by
      have hsub : D ×ˢ Ioo s c ⊆ PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S :=
        fun y hy => ⟨hDA (subset_closure hy.1),hy.2.1,hy.2.2.trans hcS⟩
      have hh := hvnonneg.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
      simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hh
    have horder := Wiener.LocalEnergy.Degenerate.plateau_barrier_order hn p ho hDb (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      hsc B v (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B) G hrawBc hrawV
      (fun a ha hac => hEB a c ha hac hcL.le) hEV
      (fun a ha hac => hPB a c ha hac hcL.le) hpathsV
      (hBC.mono (prod_mono subset_rfl (Ioc_subset_Ioc le_rfl hcL.le)))
      (fun x hx u hu => hbd x hx u ⟨hu.1,hu.2.trans hcL.le⟩)
      (fun x hx u hu => hBpos x hx u ⟨hu.1,hu.2.trans hcL.le⟩)
      hnonneg Q hQ (hinit r hr hrR) t ⟨hst,htc.le⟩
    have hsmallorder := horder.filter_mono (ae_mono (Measure.restrict_mono hsmall le_rfl))
    filter_upwards [hsmallorder,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) (R/2)).measurableSet]
      with x hx hxball
    have hBzero : B (x,t) = 0 := by
      apply hzero t ⟨hst,htL.le⟩ x
      have hw := hwidth t hst (htstop.trans (min_le_right S τ))
      have hxr : PParabolic.spatialLength x < R/2 := hxball
      dsimp only [r] at *
      linarith only [hxr,hw]
    simpa only [hBzero,sub_zero] using hx
  have hmeas : AEStronglyMeasurable v (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (PParabolic.euclideanBall (n := n) (R/2)) s stop) := by
    have hsub : PParabolic.euclideanBall (n := n) (R/2) ×ˢ Ioo s stop ⊆
        PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S := by
      intro y hy
      exact ⟨hy.1.trans (by linarith only [hR] : R/2 < R),
        hy.2.1,hy.2.2.trans_le (min_le_left S τ)⟩
    have hh := hv.1.1.mono_measure (Measure.restrict_mono hsub le_rfl)
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod] using hh
  have hsec : ∀ᵐ t ∂volume.restrict (Ioo s stop),
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) (R/2)), b0 ≤ v (x,t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hslices t ⟨ht.1.le,ht.2.trans_le (min_le_left S τ)⟩ ht.2.le
  have hae := PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections aestronglyMeasurable_const hmeas hsec
  change ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (R/2)) s stop, b0 ≤ v z at hae
  refine ⟨?_,hslices,?_⟩
  · simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod,stop,τ] using hae
  · intro z hz
    exact PParabolic.Regularity.LocalEnergy.Singular.Lower.continuous_time_lower_le_essLiminf
      (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S) (PParabolic.euclideanBall (n := n) (R/2))
      (PParabolic.Analysis.isOpen_euclideanBall (R/2)) s stop v (fun _ => b0) continuous_const hmeas hsec z hz


end Wiener.LocalEnergy.Degenerate
