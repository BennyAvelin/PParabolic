/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
import PParabolic.Analysis.SmoothCompactCutoff
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

private theorem source_truncation_local_L2_bound {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] U.interior)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (K : Set (PParabolic.Space n)) (hK : IsCompact K) (c d : ℝ)
    (hKN : K ×ˢ Icc c d ⊆ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, t.val ∈ Icc c d →
      MemLp ((K ∩ D).indicator (fun x => max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) 2 volume ∧
      (eLpNorm ((K ∩ D).indicator (fun x => max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)) 2 volume).toReal ≤ C := by
  obtain ⟨χ,hχ,hcχ,hsχ,_hχ01,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff (hK.prod isCompact_Icc) hN hKN
  obtain ⟨_Z,_hZ,_hZv,_hZg,C,hC,hbound⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_cutoff_global_energy_and_bound hn hD hDb hab p F u hu U hUrep N hN k horder χ hχ hcχ hsχ
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with t ht htd
  have hχeq (x : PParabolic.Space n) (hx : x ∈ K) : χ (x,t.val) = 1 :=
    hχone.self_of_nhdsSet (x,t.val) ⟨hx,htd⟩
  let f : PParabolic.Space n → ℝ := D.indicator (fun x => χ (x,t.val) * max ((u t).val.snd x + F.toFun (x,t.val) - k) 0)
  have heq : (K ∩ D).indicator (fun x => max ((u t).val.snd x + F.toFun (x,t.val) - k) 0) = K.indicator f := by
    funext x
    by_cases hxK : x ∈ K <;> by_cases hxD : x ∈ D
    · simp [hxK,hxD,f,hχeq x hxK]
    · simp [hxK,hxD,f]
    · simp [hxK,hxD,f]
    · simp [hxK,hxD,f]
  rw [heq]
  refine ⟨ht.1.indicator hK.measurableSet.nullMeasurableSet, ?_⟩
  have hle : eLpNorm (K.indicator f) 2 volume ≤ eLpNorm f 2 volume :=
    eLpNorm_indicator_le f hK.measurableSet.nullMeasurableSet
  calc
    (eLpNorm (K.indicator f) 2 volume).toReal ≤ (eLpNorm f 2 volume).toReal :=
      ENNReal.toReal_mono ht.1.eLpNorm_ne_top hle
    _ ≤ C := ht.2.1

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_truncation_local_L2_bound_original {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] U.interior)
    (uraw : PParabolic.Space n × ℝ → ℝ)
    (huident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (K : Set (PParabolic.Space n)) (hK : IsCompact K) (c d : ℝ)
    (hKN : K ×ˢ Icc c d ⊆ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, t.val ∈ Icc c d →
      MemLp ((K ∩ D).indicator (fun x => max (uraw (x,t.val) - k) 0)) 2 volume ∧
      (eLpNorm ((K ∩ D).indicator (fun x => max (uraw (x,t.val) - k) 0)) 2 volume).toReal ≤ C := by
  obtain ⟨C,hC,hbound⟩ := Wiener.Resolutivity.Dirichlet.source_truncation_local_L2_bound hn hD hDb hab p F u hu U hUrep N hN k horder K hK c d hKN
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,huident] with t ht hi htd
  have heq : (K ∩ D).indicator (fun x => max (uraw (x,t.val) - k) 0) =ᵐ[volume]
      (K ∩ D).indicator (fun x => max ((u t).val.snd x + F.toFun (x,t.val) - k) 0) := by
    filter_upwards [(ae_restrict_iff' hD.measurableSet).mp hi] with x hx
    by_cases hmem : x ∈ K ∩ D
    · simp [hmem, hx hmem.2]
    · simp [hmem]
  exact ⟨(ht htd).1.ae_eq heq.symm, (eLpNorm_congr_ae heq).symm ▸ (ht htd).2⟩

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_cutoff_global_energy_original {n : ℕ} (hn : 1 ≤ n)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) (p : PParabolic.Exponent)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (U : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hUrep : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure a b] U.interior)
    (uraw : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (huident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (hGident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      ∀ i : Fin n, G (x,t.val) i = (u t).val.fst.val.snd x i +
        fderiv ℝ (fun y => F.toFun (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (k : ℝ)
    (horder : ∀ z ∈ N, z.1 ∈ frontier D → z.2 ∈ Icc a b → F.toFun z ≤ k)
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) (hsχ : tsupport χ ⊆ N) :
    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))),
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] D.indicator (fun x =>
          χ (x,t.val) * max (uraw (x,t.val) - k) 0)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ i : Fin n,
        (fun x => (Z t).val.snd x i) =ᵐ[volume] D.indicator (fun x =>
          χ (x,t.val) * (if k < uraw (x,t.val) then G (x,t.val) i else 0) +
          max (uraw (x,t.val) - k) 0 * fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
  obtain ⟨Z,hZ,hZv,hZg,_C,_hC,_hbound⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_cutoff_global_energy_and_bound hn hD hDb hab p F u hu U hUrep N hN k horder χ hχ hcχ hsχ
  refine ⟨Z,hZ,?_,?_⟩
  · filter_upwards [hZv,huident] with t ht hi
    filter_upwards [ht, (ae_restrict_iff' hD.measurableSet).mp hi] with x hx hsource
    by_cases hd : x ∈ D
    · simpa [Set.indicator_of_mem hd, hsource hd] using hx
    · simpa [Set.indicator_of_notMem hd] using hx
  · filter_upwards [hZg,huident,hGident] with t ht hi hg
    intro i
    filter_upwards [ht i, (ae_restrict_iff' hD.measurableSet).mp hi,
      (ae_restrict_iff' hD.measurableSet).mp hg] with x hx hsource hgrad
    by_cases hd : x ∈ D
    · simpa [Set.indicator_of_mem hd, hsource hd, hgrad hd i] using hx
    · simpa [Set.indicator_of_notMem hd] using hx

end Wiener.Resolutivity.Dirichlet
end
