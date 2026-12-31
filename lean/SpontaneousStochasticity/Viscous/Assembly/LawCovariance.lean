module

public import SpontaneousStochasticity.Viscous.Assembly.Law
public import SpontaneousStochasticity.Scale.Path
public import SpontaneousStochasticity.Gauge.Covariance
import SpontaneousStochasticity.Scale.WeakTransport
import SpontaneousStochasticity.Viscous.Assembly.IterationCovariance
import SpontaneousStochasticity.Viscous.Assembly.KilledTestCovariance
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import Algsuperdiff.Assumptions.ShellField.SequenceLaw

/-! # Affine covariance of the viscous path laws -/

public section

namespace SpontaneousStochasticity.Viscous

open DivergenceFormProcess.Form Filter Homogenization MarkovProcess MarkovProcess.Semigroup
open MeasureTheory Scale Set
open scoped BoundedContinuousFunction NNReal Pointwise Topology

noncomputable section

variable {d : ℕ}

private theorem inverseAffineDatum_restrict_pullback (z c : Vec d) (r : ℝ)
    {s : ℝ} (hs : 0 < s) (f : Vec d →ᵇ ℝ) :
    viscousAffineCubeBCF z c r hs (restrictBCF (openCube c r) (viscousInverseAffineDatum z s f)) =
      restrictBCF (openCube (s⁻¹ • (c - z)) (r / s)) f := by
  ext x
  have hx : z + s • (x : Vec d) ∈ openCube c r := by
    rw [openCube_eq_affine_image z c r hs, mem_translateSet_iff_sub_mem,
      add_comm z (s • (x : Vec d)), add_sub_cancel_right]
    exact ⟨x, x.2, rfl⟩
  have he := viscousAffineCubeBCF_extend z c r hs
    (restrictBCF (openCube c r) (viscousInverseAffineDatum z s f)) x
  rw [extendCubeDatum_apply, extendCubeDatum_apply, dite_eq_left x.2, dite_eq_left hx] at he
  refine he.trans ?_
  change f (s⁻¹ • ((z + s • (x : Vec d)) - z)) = f x
  rw [add_comm z (s • (x : Vec d)), add_sub_cancel_right,
    smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

private theorem integral_viscousPathTest_triadic (hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (z : Vec d) (l : ℤ) (c : Vec d) {r : ℝ} (hr : 0 < r)
    {k : ℕ} (lam : Fin k → PositiveShift) (f : Fin k → Vec d →ᵇ ℝ) (x : Vec d) :
    let s : ℝ := (3 : ℝ) ^ l
    let b : ℝ := (3 : ℝ) ^ (-gamma * (l : ℝ))
    let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    let j' := Gauge.dilateOmegaReg l (Gauge.translateOmegaReg z j)
    let c' := s⁻¹ • (c - z)
    let r' := r / s
    let nu' : {v : ℝ // 0 < v} := ⟨b * nu.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _) nu.2⟩
    let Q' := openCube c' r'
    x ∈ Q' →
      (∫ w, viscousPathTest Q' lam f w
        ∂(affinePullbackLaw z s t.toNNReal (livePathLawFor hd hgamma j nu (z + s • x))).toMeasure) =
      ∫ w, viscousPathTest Q' lam f w ∂(livePathLawFor hd hgamma j' nu' x).toMeasure := by
  let : NeZero d := ⟨by omega⟩
  intro s b t j' c' r' nu' Q' hx
  have hs : 0 < s := zpow_pos (by norm_num) _
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have hr' : 0 < r' := div_pos hr hs
  have hxold : z + s • x ∈ openCube c r := by
    rw [openCube_eq_affine_image z c r hs, mem_translateSet_iff_sub_mem,
      add_comm z (s • x), add_sub_cancel_right]
    exact ⟨x, hx, rfl⟩
  let oldLam (i : Fin k) : PositiveShift :=
    ⟨t⁻¹ * (lam i).1, mul_pos (inv_pos.mpr ht) (lam i).2⟩
  let oldF (i : Fin k) := viscousInverseAffineDatum z s (f i)
  let dataOld := List.ofFn fun i => (oldLam i, restrictBCF (openCube c r) (oldF i))
  let transfer (a : PositiveShift × (openCube c r →ᵇ ℝ)) :
      PositiveShift × (Q' →ᵇ ℝ) :=
    (⟨t * a.1.1, mul_pos ht a.1.2⟩, viscousAffineCubeBCF z c r hs a.2)
  have heq : dataOld.map transfer = List.ofFn fun i => (lam i, restrictBCF Q' (f i)) := by
    unfold dataOld
    rw [List.map_ofFn]
    congr 1
    funext i
    apply Prod.ext
    · apply Subtype.ext
      change t * (t⁻¹ * (lam i).1) = (lam i).1
      rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    · exact inverseAffineDatum_restrict_pullback z c r hs (f i)
  have hscale := viscousCubeIterate_triadic hd hgamma j nu z l c hr dataOld x
  change viscousCubeIterate hd hgamma j nu c hr dataOld (z + s • x) =
    t ^ dataOld.length * viscousCubeIterate hd hgamma j' nu' c' hr' (dataOld.map transfer) x at hscale
  rw [heq, show dataOld.length = k from List.length_ofFn] at hscale
  unfold affinePullbackLaw
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_affinePullbackPath z s t.toNNReal).measurable.aemeasurable
    (measurable_viscousPathTest (viscousCube_domain c' r').isOpen lam f).aestronglyMeasurable]
  have hpath (w : ContinuousPath (Vec d)) :
      viscousPathTest Q' lam f (affinePullbackPath z s t.toNNReal w) =
        (t ^ k)⁻¹ * viscousPathTest (openCube c r) oldLam oldF w :=
    viscousKilledPathTest_triadic gamma z l c r (fun i => (lam i).1) f w
  have hintegral :
      (∫ w, viscousPathTest Q' lam f (affinePullbackPath z s t.toNNReal w)
        ∂(livePathLawFor hd hgamma j nu (z + s • x)).toMeasure) =
      ∫ w, (t ^ k)⁻¹ * viscousPathTest (openCube c r) oldLam oldF w
        ∂(livePathLawFor hd hgamma j nu (z + s • x)).toMeasure :=
    integral_congr_ae (Filter.Eventually.of_forall hpath)
  change (∫ w, viscousPathTest Q' lam f (affinePullbackPath z s t.toNNReal w)
      ∂(livePathLawFor hd hgamma j nu (z + s • x)).toMeasure) = _
  rw [hintegral, integral_const_mul,
    integral_viscousPathTest_cube hd (livePathLawFor_isViscousPathFamily hd hgamma j nu)
      c hr hxold oldLam oldF,
    integral_viscousPathTest_cube hd (livePathLawFor_isViscousPathFamily hd hgamma j' nu')
      c' hr' hx lam f]
  change (t ^ k)⁻¹ * viscousCubeIterate hd hgamma j nu c hr dataOld (z + s • x) = _
  rw [hscale, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_mul]

/-- Joint translation and triadic rescaling of the canonical laws, including
the corresponding viscosity and clock rescaling. -/
theorem viscousPathLaw_affine (hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (z : Vec d) (l : ℤ) (x : Vec d) :
    let s : ℝ := (3 : ℝ) ^ l
    let b : ℝ := (3 : ℝ) ^ (-gamma * (l : ℝ))
    let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    let j' := Gauge.dilateOmegaReg l (Gauge.translateOmegaReg z j)
    let nu' : {v : ℝ // 0 < v} := ⟨b * nu.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _) nu.2⟩
    affinePullbackLaw z s t.toNNReal (livePathLawFor hd hgamma j nu (z + s • x)) =
      livePathLawFor hd hgamma j' nu' x := by
  intro s b t j' nu'
  have hs : 0 < s := zpow_pos (by norm_num) _
  let P := affinePullbackLaw z s t.toNNReal (livePathLawFor hd hgamma j nu (z + s • x))
  let P' := livePathLawFor hd hgamma j' nu' x
  change P = P'
  apply pathLaw_ext_of_positiveIntegralDiscountTests
  intro k n f
  let lam (i : Fin k) : PositiveShift :=
    ⟨(n i : ℝ) + 1, by change 0 < (n i : ℝ) + 1; positivity⟩
  change (∫ w, viscousPathTest univ lam f w ∂P.toMeasure) =
    ∫ w, viscousPathTest univ lam f w ∂P'.toMeasure
  have hl := tendsto_integral_viscousPathTest_wholeSpaceCube P lam f
  have hr := tendsto_integral_viscousPathTest_wholeSpaceCube P' lam f
  apply tendsto_nhds_unique hl
  apply hr.congr'
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)
  filter_upwards [hp.eventually_gt_atTop ‖x‖] with m hm
  let R : ℝ := 2 * (3 : ℝ) ^ m
  have hR : 0 < R := by dsimp [R]; positivity
  have hx : x ∈ wholeSpaceCube d m := by
    refine mem_wholeSpaceCube_iff.mpr fun i => abs_lt.mp ?_
    exact (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans_lt hm
  have hQ : openCube (s⁻¹ • (z - z)) ((R * s) / s) = wholeSpaceCube d m := by
    rw [sub_self, smul_zero, mul_div_cancel_right₀ _ hs.ne', viscous_wholeSpaceCube_eq_openCube]
  have h := integral_viscousPathTest_triadic hd hgamma j nu z l z (r := R * s)
    (mul_pos hR hs) lam f x
  change x ∈ openCube (s⁻¹ • (z - z)) ((R * s) / s) → _ at h
  have he := h (hQ.symm ▸ hx)
  change (∫ w, viscousPathTest (openCube (s⁻¹ • (z - z)) ((R * s) / s)) lam f w ∂P.toMeasure) =
    ∫ w, viscousPathTest (openCube (s⁻¹ • (z - z)) ((R * s) / s)) lam f w ∂P'.toMeasure at he
  rw [hQ] at he
  exact he.symm

/-- Shifting a path by the negative translation sends the original law to
the law at the translated sample. -/
theorem viscousPathLaw_translate (hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (z x : Vec d) :
    (livePathLawFor hd hgamma j nu (x + z)).map (affinePullbackPath z 1 1) =
      livePathLawFor hd hgamma (Gauge.translateOmegaReg z j) nu x := by
  have heq : Gauge.dilateOmegaReg 0 (Gauge.translateOmegaReg z j) = Gauge.translateOmegaReg z j :=
    Subtype.ext (Shell.dilate_zero gamma (Gauge.translateOmegaReg z j).1)
  have h := viscousPathLaw_affine hd hgamma j nu z 0 x
  simpa only [affinePullbackLaw, zpow_zero, Int.cast_zero, mul_zero, Real.rpow_zero,
    Real.toNNReal_one, one_smul, add_comm z x, heq, one_mul] using h

/-- Dilation by the inverse spatial scale and multiplication of the clock
send the law to the dilated sample with its rescaled viscosity. -/
theorem viscousPathLaw_dilate (hd : 2 ≤ d) {gamma : ℝ}
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : {v : ℝ // 0 < v}) (l : ℤ) (x : Vec d) :
    let s : ℝ := (3 : ℝ) ^ l
    let t : ℝ := (3 : ℝ) ^ ((2 - gamma) * (l : ℝ))
    let nu' : {v : ℝ // 0 < v} := ⟨(3 : ℝ) ^ (-gamma * (l : ℝ)) * nu.1,
      mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) _) nu.2⟩
    (livePathLawFor hd hgamma j nu (s • x)).map (affinePullbackPath 0 s t.toNNReal) =
      livePathLawFor hd hgamma (Gauge.dilateOmegaReg l j) nu' x := by
  have heq : Gauge.translateOmegaReg (0 : Vec d) j = j := by
    apply Subtype.ext
    funext n
    exact Algsuperdiff.Frozen.Assumptions.ShellField.translate_zero (j.1 n)
  simpa only [affinePullbackLaw, zero_add, heq] using viscousPathLaw_affine hd hgamma j nu 0 l x

end

end SpontaneousStochasticity.Viscous
