module

public import SpontaneousStochasticity.Gaussian.Nondeg.J4.Representation
public import SpontaneousStochasticity.Gaussian.Nondeg.Fourier.SymbolIntegral
import SpontaneousStochasticity.Gaussian.Nondeg.J4.ProbeGradient
import SpontaneousStochasticity.Gaussian.Nondeg.Fourier.CompactDensity

/-!
# Identification of the Gaussian stationary projection

In the vector first chaos, the stationary potential projection of the origin
forcing is the entrywise whole-space Euclidean gradient projection.
-/

public section

namespace SpontaneousStochasticity.Gaussian

open Homogenization hiding VectorL2 ScalarL2
open MeasureTheory Filter
open Algsuperdiff.Frozen.Assumptions.ShellField Algsuperdiff.Probability.Stationary
open EuclideanProjection
open scoped ContDiff Convolution InnerProductSpace Topology

noncomputable section

variable {d : ℕ} {psi : Vec d → ℝ} (hpsi : IsShellProfile d psi) (gamma a : ℝ)

/-- The coefficient of the reflected profile in the ordered noise entry `p`. -/
@[expose] def j4_forcingCoefficient (a : ℝ) (e : Vec d) (p : Fin d × Fin d) : HilbertVec d :=
  HilbertVec.ofVec fun i =>
    (a / Real.sqrt 2) *
      ((if i = p.1 then e p.2 else 0) - (if i = p.2 then e p.1 else 0))

private theorem j4_coord_forcing (e : Vec d)
    (hmem : MemLp (originForcing e) 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)
    (i : Fin d) :
    vectorL2Coord i (zeroShellForcingL2 (gaussianShellLaw d gamma a psi) e hmem) =
      ∑ k, e k • gaussianChaosPoint hpsi gamma a 0 i k := by
  apply Lp.ext
  filter_upwards [j4_ae_vectorCoord i (zeroShellForcingL2 _ e hmem),
    coeFn_zeroShellForcingL2 _ e hmem, Lp.coeFn_finsetSum
      (s := Finset.univ) (fun k => e k • gaussianChaosPoint hpsi gamma a 0 i k),
    ae_all_iff.2 (fun k => Lp.coeFn_smul (e k) (gaussianChaosPoint hpsi gamma a 0 i k)),
    ae_all_iff.2 (fun k => ae_gaussianChaosPoint hpsi gamma a 0 i k)]
    with b hb hF hsum hs hp
  rw [hb, hF, hsum]
  rw [Finset.sum_apply]
  change ∑ k, b 0 i k * e k = _
  exact Finset.sum_congr rfl fun k _ => by rw [hs k, Pi.smul_apply, hp k, smul_eq_mul, mul_comm]

private theorem j4_forcing_mem_vectorChaos (e : Vec d)
    (hmem : MemLp (originForcing e) 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) :
    zeroShellForcingL2 (gaussianShellLaw d gamma a psi) e hmem ∈ j4_vectorChaos hpsi gamma a := by
  apply (j4_mem_vectorChaos hpsi gamma a).2
  intro i
  rw [j4_coord_forcing hpsi gamma a]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
    (gaussianChaosPoint_mem_firstChaos hpsi gamma a 0 i k)

private theorem j4_slice_spatialTest (l k : Fin d) (p : Fin d × Fin d)
    (f : GaussianSpatialL2 d) :
    j4_noiseSlice p (chaosSpatialTest l k f) = (1 / Real.sqrt 2 : ℝ) •
      ((if p = (l, k) then f else 0) - (if p = (k, l) then f else 0)) := by
  apply Lp.ext
  let L : GaussianSpatialL2 d := if p = (l, k) then f else 0
  let R : GaussianSpatialL2 d := if p = (k, l) then f else 0
  filter_upwards [j4_ae_noiseSlice p (chaosSpatialTest l k f),
    j4_ae_at_noiseEntry p (ae_chaosSpatialTest l k f),
    Lp.coeFn_smul (1 / Real.sqrt 2) (L - R), Lp.coeFn_sub L R,
    Lp.coeFn_zero ℝ 2 (volume : Measure (Vec d))] with x h₁ h₂ h₃ h₄ h₅
  change _ = ((1 / Real.sqrt 2 : ℝ) • (L - R)) x
  rw [h₁, h₂, h₃, Pi.smul_apply, h₄, Pi.sub_apply]
  have hL : L x = if p = (l, k) then f x else 0 := by
    by_cases h : p = (l, k)
    · simp only [L, h, ite_true]
    · simpa only [L, h, ite_false, Pi.zero_apply] using h₅
  have hR : R x = if p = (k, l) then f x else 0 := by
    by_cases h : p = (k, l)
    · simp only [R, h, ite_true]
    · simpa only [R, h, ite_false, Pi.zero_apply] using h₅
  rw [hL, hR]
  rfl

private theorem j4_coord_reflectedProfile (c : HilbertVec d) (i : Fin d) :
    vectorL2Coord i (reflectedProfileVector hpsi c) = c i • profileTranslateLp hpsi 0 := by
  apply Lp.ext
  filter_upwards [j4_ae_vectorCoord i (reflectedProfileVector hpsi c),
    ae_reflectedProfileVector hpsi c, Lp.coeFn_smul (c i) (profileTranslateLp hpsi 0),
    profileTranslateLp_coeFn hpsi 0] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, PiLp.smul_apply, Pi.smul_apply, h₄, zero_sub, smul_eq_mul, smul_eq_mul, mul_comm]

private theorem j4_vectorTransform_forcing (e : Vec d)
    (hmem : MemLp (originForcing e) 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)
    (p : Fin d × Fin d) :
    j4_vectorTransform hpsi gamma a (zeroShellForcingL2 (gaussianShellLaw d gamma a psi) e hmem) p =
      reflectedProfileVector hpsi (j4_forcingCoefficient a e p) := by
  apply j4_vector_ext
  intro i
  rw [j4_coord_vectorTransform, j4_coord_forcing hpsi gamma a, j4_coord_reflectedProfile, map_sum, map_sum]
  have hpt (k : Fin d) :
      j4_scalarTransform hpsi gamma a (gaussianChaosPoint hpsi gamma a 0 i k) =
        a • chaosSpatialTest i k (profileTranslateLp hpsi 0) :=
    (j4_scalarTransform_of_mem hpsi gamma a (gaussianChaosPoint_mem_firstChaos hpsi gamma a 0 i k)).trans
      (chaosIsometry_point hpsi gamma a 0 i k)
  let T := profileTranslateLp hpsi 0
  rcases p with ⟨l, k⟩
  have he (j : Fin d) : j4_noiseSlice (l, k)
      (j4_scalarTransform hpsi gamma a (e j • gaussianChaosPoint hpsi gamma a 0 i j)) =
        (a / Real.sqrt 2) •
          (((if l = i ∧ k = j then e j else 0) - (if l = j ∧ k = i then e j else 0)) • T) := by
    rw [map_smul, hpt, map_smul, map_smul, j4_slice_spatialTest]
    simp only [Prod.mk.injEq, T]
    split <;> split <;>
      simp only [sub_self, smul_zero, sub_zero, zero_sub, smul_neg, smul_smul, div_eq_mul_inv,
        one_mul, zero_smul, neg_smul, mul_comm (e j) (a * (Real.sqrt 2)⁻¹)]
  simp_rw [he, ← Finset.smul_sum, ← Finset.sum_smul]
  rw [Finset.sum_sub_distrib]
  change (a / Real.sqrt 2) • (_ • T) =
    ((a / Real.sqrt 2) * ((if i = l then e k else 0) - (if i = k then e l else 0))) • T
  rw [mul_smul]
  congr 2
  by_cases hl : l = i
  · subst l
    by_cases hk : k = i
    · subst k
      simp
    · simp [hk, Ne.symm hk]
  · by_cases hk : k = i
    · subst k
      simp [hl, Ne.symm hl]
    · simp [hl, hk, Ne.symm hl, Ne.symm hk]

private def j4_antisymEntry (l k : Fin d) (G : SpatialVectorL2 d) : J4SpatialSum d :=
  WithLp.toLp 2 fun p =>
    (a / Real.sqrt 2) •
      ((if p = (l, k) then G else 0) - (if p = (k, l) then G else 0))

private theorem j4_continuous_antisymEntry (l k : Fin d) :
    Continuous (j4_antisymEntry a l k) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d × Fin d => SpatialVectorL2 d)).symm.continuous.comp
  apply continuous_pi
  intro p
  have h₁ : Continuous (fun G : SpatialVectorL2 d => if p = (l, k) then G else 0) := by
    by_cases h : p = (l, k)
    · simp only [h, ite_true]
      exact continuous_id
    · simpa only [h, ite_false] using (continuous_const : Continuous (fun _ : SpatialVectorL2 d => (0 : SpatialVectorL2 d)))
  have h₂ : Continuous (fun G : SpatialVectorL2 d => if p = (k, l) then G else 0) := by
    by_cases h : p = (k, l)
    · simp only [h, ite_true]
      exact continuous_id
    · simpa only [h, ite_false] using (continuous_const : Continuous (fun _ : SpatialVectorL2 d => (0 : SpatialVectorL2 d)))
  exact (h₁.sub h₂).const_smul (a / Real.sqrt 2)

private theorem j4_probeGradient_transform (l k : Fin d) {h : Vec d → ℝ}
    (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (G : SpatialVectorL2 d)
    (hG : G =ᵐ[volume] fun x => HilbertVec.ofVec (fun i =>
      fderiv ℝ ((fun y => psi (-y)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x (basisVec i))) :
    j4_vectorTransform hpsi gamma a (j4_vectorOfCoords fun i =>
      gaussianChaosEntry hpsi gamma a l k
        (IsProbeR.of_smooth (j4_probePartial_smooth hs i) (j4_probePartial_compact hc i))) =
      j4_antisymEntry a l k G := by
  apply PiLp.ext
  intro p
  apply j4_vector_ext
  intro i
  let hp := IsProbeR.of_smooth (j4_probePartial_smooth hs i) (j4_probePartial_compact hc i)
  have hc' := gaussianChaosEntry_mem_firstChaos hpsi gamma a l k (j4_probePartial_smooth hs i) hp
  rw [j4_coord_vectorTransform, j4_coord_vectorOfCoords, j4_scalarTransform_of_mem hpsi gamma a hc',
    chaosIsometry_entry hpsi gamma a l k (j4_probePartial_smooth hs i) hp, map_smul,
    j4_slice_spatialTest, j4_profilePartial_eq_coord hpsi hs hc G hG]
  change _ = vectorL2Coord i
    ((a / Real.sqrt 2) • ((if p = (l, k) then G else 0) - (if p = (k, l) then G else 0)))
  rw [map_smul, map_sub, smul_smul]
  simp only [div_eq_mul_inv, one_mul]
  split <;> split <;> simp_all only [map_zero]

private theorem j4_projected_antisymEntry_sum (e : Vec d) :
    (∑ p : Fin d × Fin d, j4_antisymEntry a p.1 p.2
        (euclideanGradientProjection d (reflectedProfileVector hpsi
          (HilbertVec.ofVec fun i => if i = p.1 then e p.2 else 0)))) =
      WithLp.toLp 2 (fun p => euclideanGradientProjection d
        (reflectedProfileVector hpsi (j4_forcingCoefficient a e p))) := by
  classical
  apply PiLp.ext
  intro p
  let v (q : Fin d × Fin d) := reflectedProfileVector hpsi
    (HilbertVec.ofVec fun i => if i = q.1 then e q.2 else 0)
  let P := euclideanGradientProjection d
  change (∑ q : Fin d × Fin d, j4_antisymEntry a q.1 q.2 (P (v q))) p = _
  have hev := map_sum (PiLp.proj (𝕜 := ℝ) (p := 2)
    (β := fun _ : Fin d × Fin d => SpatialVectorL2 d) p)
    (fun q => j4_antisymEntry a q.1 q.2 (P (v q))) Finset.univ
  change (∑ q : Fin d × Fin d, j4_antisymEntry a q.1 q.2 (P (v q))) p = _ at hev
  rw [hev]
  change (∑ q : Fin d × Fin d, (a / Real.sqrt 2) •
    ((if p = q then P (v q) else 0) - (if p = q.swap then P (v q) else 0))) =
      P (reflectedProfileVector hpsi (j4_forcingCoefficient a e p))
  simp_rw [smul_sub, smul_ite, smul_zero]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have he (q : Fin d × Fin d) : p = q.swap ↔ p.swap = q := by
    constructor <;> intro h <;> simpa only [Prod.swap_swap] using congrArg Prod.swap h
  simp_rw [he]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← smul_sub, ← map_sub, ← map_smul]
  congr 1
  apply j4_vector_ext
  intro i
  rw [map_smul, map_sub]
  simp only [v, j4_coord_reflectedProfile, j4_forcingCoefficient, HilbertVec.ofVec,
    Prod.fst_swap, Prod.snd_swap, ← sub_smul, smul_smul]

private theorem j4_potential_preimage (hd : 2 ≤ d) (e : Vec d) :
    letI := gaussianChaos_invariant hpsi gamma a
    ∃ q : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure,
      q ∈ j4_vectorChaos hpsi gamma a ∧ q ∈ stationaryPotentialSubspace ∧
        j4_vectorTransform hpsi gamma a q = WithLp.toLp 2 (fun p =>
          euclideanGradientProjection d (reflectedProfileVector hpsi (j4_forcingCoefficient a e p))) := by
  let := gaussianChaos_invariant hpsi gamma a
  let Q := j4_vectorChaos hpsi gamma a
  let K := stationaryPotentialSubspace
    (μ := (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) (d := d)
  let S := K.comap Q.subtype
  have : CompleteSpace Q := (j4_isClosed_vectorChaos hpsi gamma a).completeSpace_coe
  have hS : IsClosed (S : Set Q) :=
    (horizontalGradientRange (μ := (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)
      (d := d)).isClosed_topologicalClosure.preimage Q.subtypeL.continuous
  let : CompleteSpace S := hS.completeSpace_coe
  let A := (j4_vectorChaosIsometry hpsi gamma a).comp S.subtypeₗᵢ
  have hclosed : IsClosed (LinearMap.range A.toLinearMap : Set (J4SpatialSum d)) := by
    exact A.isometry.isClosedEmbedding.isClosed_range
  classical
  have hterm (p : Fin d × Fin d) :
      j4_antisymEntry a p.1 p.2
        (euclideanGradientProjection d (reflectedProfileVector hpsi
          (HilbertVec.ofVec fun i => if i = p.1 then e p.2 else 0))) ∈
        LinearMap.range A.toLinearMap := by
    obtain ⟨h, G, hh, hG, ht⟩ :=
      exists_compactTests_tendsto hd hpsi (HilbertVec.ofVec fun i => if i = p.1 then e p.2 else 0)
    apply hclosed.mem_of_tendsto ((j4_continuous_antisymEntry a p.1 p.2).continuousAt.tendsto.comp ht)
    apply Eventually.of_forall
    intro n
    let entry (i : Fin d) := gaussianChaosEntry hpsi gamma a p.1 p.2
      (IsProbeR.of_smooth (j4_probePartial_smooth (hh n).1 i) (j4_probePartial_compact (hh n).2 i))
    let F := j4_vectorOfCoords entry
    have hQ : F ∈ Q := by
      apply (j4_mem_vectorChaos hpsi gamma a).2
      intro i
      rw [j4_coord_vectorOfCoords]
      exact gaussianChaosEntry_mem_firstChaos _ _ _ _ _ (j4_probePartial_smooth (hh n).1 i) _
    have hK : F ∈ K := by
      apply Submodule.le_topologicalClosure _
      refine ⟨-(gaussianChaosEntry hpsi gamma a p.1 p.2 (IsProbeR.of_smooth (hh n).1 (hh n).2)), ?_⟩
      have hN := (j4_hasHorizontalGradient_entry hpsi gamma a p.1 p.2 (hh n).1 (hh n).2).smul (-1)
      rw [neg_one_smul, neg_one_smul] at hN
      convert hN using 1
      apply j4_vector_ext
      intro i
      simp only [F, entry, j4_coord_vectorOfCoords, map_neg, neg_neg]
    refine ⟨⟨⟨F, hQ⟩, hK⟩, ?_⟩
    change j4_vectorTransform hpsi gamma a F = _
    exact j4_probeGradient_transform hpsi gamma a p.1 p.2 (hh n).1 (hh n).2 (G n) (hG n)
  have hsum := Submodule.sum_mem (LinearMap.range A.toLinearMap) (t := Finset.univ) (fun p _ => hterm p)
  rw [j4_projected_antisymEntry_sum hpsi a e] at hsum
  obtain ⟨u, hu⟩ := hsum
  exact ⟨u.1.1, u.1.2, u.2, hu⟩

private theorem j4_projection_residual (hd : 2 ≤ d)
    {F q : VectorL2 d (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure}
    (hF : F ∈ j4_vectorChaos hpsi gamma a) (hq : q ∈ j4_vectorChaos hpsi gamma a)
    (h : ∀ p, j4_vectorTransform hpsi gamma a q p =
      euclideanGradientProjection d (j4_vectorTransform hpsi gamma a F p)) :
    letI := gaussianChaos_invariant hpsi gamma a
    F - q ∈ stationarySolenoidalSubspace := by
  let := gaussianChaos_invariant hpsi gamma a
  rw [stationarySolenoidalSubspace, stationaryPotentialSubspace, Submodule.orthogonal_closure,
    Submodule.mem_orthogonal']
  rintro G ⟨f, hf⟩
  rw [← j4_inner_vectorTransform hpsi gamma a _ _ (Submodule.sub_mem _ hF hq),
    map_sub, PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro p _
  rw [PiLp.sub_apply, h p]
  exact Submodule.starProjection_inner_eq_zero _ _
    (Submodule.starProjection_eq_self_iff.mp
      (j4_vectorTransform_horizontalGradient hpsi gamma a hd p hf))

/-- The canonical ABK projected forcing belongs to the vector first chaos,
and its isometric image is the Euclidean gradient projection in each
ordered noise entry. -/
theorem zeroShellProjectedForcing_eq (hd : 2 ≤ d)
    (hstationary : ∀ z : Vec d, Measure.map (translateReg z)
      (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure =
      (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure)
    (e : Vec d)
    (hmem : MemLp (originForcing e) 2 (zeroShellRegLaw (gaussianShellLaw d gamma a psi)).toMeasure) :
    let q := zeroShellProjectedForcing (gaussianShellLaw d gamma a psi) hstationary e hmem
    q ∈ j4_vectorChaos hpsi gamma a ∧
      ∀ p, j4_vectorTransform hpsi gamma a q p =
        euclideanGradientProjection d (reflectedProfileVector hpsi (j4_forcingCoefficient a e p)) := by
  let := gaussianChaos_invariant hpsi gamma a
  obtain ⟨q, hq, hPot, hproj⟩ := j4_potential_preimage hpsi gamma a hd e
  have hf (p : Fin d × Fin d) : j4_vectorTransform hpsi gamma a q p =
      euclideanGradientProjection d (reflectedProfileVector hpsi (j4_forcingCoefficient a e p)) :=
    congrArg (fun G : J4SpatialSum d => G p) hproj
  have he : q = zeroShellProjectedForcing (gaussianShellLaw d gamma a psi) hstationary e hmem :=
    eq_stationaryPotentialProjection_of_mem_of_sub_mem_orthogonal hPot
      (j4_projection_residual hpsi gamma a hd (j4_forcing_mem_vectorChaos hpsi gamma a e hmem)
        hq (fun p => (hf p).trans (congrArg (euclideanGradientProjection d)
          (j4_vectorTransform_forcing hpsi gamma a e hmem p).symm)))
  exact ⟨he ▸ hq, fun p => he ▸ hf p⟩

end

end SpontaneousStochasticity.Gaussian
