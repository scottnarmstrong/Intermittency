module

public import AnomalousScaling.Weighted.Defs.Observables
public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.HomogModel.Diffusivity
public import Algsuperdiff.Section4.Support.AffineExcess
import AnomalousScaling.Frozen.eq_affineSlope_iff
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.RegAB.Forcing
import AnomalousScaling.Prelim.RegAB.Rigid
import AnomalousScaling.Weighted.Affine.OneStep
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction
import Algsuperdiff.Section4.Provider.ExcessDecay.IterationLemmaProvider
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepCornerSeamCore
import Algsuperdiff.Section4.Provider.ExcessDecay.SlopeStabilityEndpoints
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-!
# Regularity on good children

The slope, excess and oscillation estimates of AZ Lemma `l.wt.goodchild`
(sections/08-weighted.tex:274–293).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (vecNorm_eq_sqrt_vecNormSq)
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.Prelim

variable {d : ℕ}

private theorem goodChild_fit_rotate {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (z : Vec d) (i : ℤ)
    (u : Vec d → ℝ) {a : ℝ} {ξ : Vec d}
    (hfit : IsAffineMinimizer (rotCube R z i) u a ξ) :
    let f := fun y ↦ u (matVecMul R y)
    IsAffineMinimizer (cube z i) f a (matVecMul (matTranspose R) ξ) ∧
      affineExcess (cube z i) f = affineExcess (rotCube R z i) u := by
  intro f
  have hdist (b : ℝ) (v : Vec d) : affineDistOn (cube z i) f b
      (matVecMul (matTranspose R) v) = affineDistOn (rotCube R z i) u b v := by
    have h := volumeAverage_comp_rigid hR 0 (rotCube R z i)
      (fun x ↦ (u x - affineEval b v x) ^ 2)
    simp only [add_zero, reg_preimage_rotCube hR] at h
    unfold affineDistOn normalizedL2On
    rw [← h]
    refine congrArg Real.sqrt (congrArg (volumeAverage _) (funext fun y ↦ ?_))
    have hdot : vecDot (matVecMul (matTranspose R) v) y = vecDot v (matVecMul R y) := by
      rw [← vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR) v (matVecMul R y),
        matVecMul_transpose_matVecMul hR]
    simp only [affineEval, hdot, f]
  have hraw : affineExcessRaw (cube z i) f = affineExcessRaw (rotCube R z i) u := by
    refine congrArg sInf (Set.Subset.antisymm ?_ ?_)
    · rintro _ ⟨⟨b, v⟩, rfl⟩
      have h := hdist b (matVecMul R v)
      rw [matVecMul_transpose_matVecMul hR] at h
      exact ⟨(b, matVecMul R v), h.symm⟩
    · rintro _ ⟨⟨b, v⟩, rfl⟩
      exact ⟨(b, matVecMul (matTranspose R) v), hdist b v⟩
  refine ⟨(hdist a ξ).trans (hfit.trans hraw.symm), ?_⟩
  have hvol : volume (cube z i) = volume (rotCube R z i) := by
    simpa only [zero_add] using volume_cube_eq_rotCube hR 0 z i
  simp only [affineExcess, hvol, hraw]

private theorem goodChild_normalizer [NeZero d] (z : Vec d) (i : ℤ) :
    ((volume (cube z i)).toReal) ^ (-(d : ℝ)⁻¹) = (3 : ℝ) ^ (-i) := by
  rw [(compare_cube_domain z i).2.2.2, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have hn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [show (d : ℝ) * -(d : ℝ)⁻¹ = -1 by field_simp, Real.rpow_neg_one, zpow_neg]

private theorem goodChild_axis_endpoints [NeZero d] (z : Vec d) (i : ℤ)
    {f : Vec d → ℝ} (hf : MemScalarL2 (cube z i) f) {a : ℝ} {ξ : Vec d}
    (hfit : IsAffineMinimizer (cube z i) f a ξ) :
    affineExcess (cube z i) f + slopeMagnitude ξ ≤ endpointConst d 1 *
      cubeOscillation (cube z i) i f := by
  let L : ℝ := 3 ^ i
  let b : Vec d := z - fun _ ↦ L / 2
  have hcube : cube z i = axisCube b L := by
    ext y
    rw [compare_mem_cube, axisCube, Set.mem_univ_pi]
    refine forall_congr' fun j ↦ ?_
    change |y j - z j| < L / 2 ↔ b j < y j ∧ y j < b j + L
    rw [abs_lt]
    change -(L / 2) < y j - z j ∧ y j - z j < L / 2 ↔
      z j - L / 2 < y j ∧ y j < z j - L / 2 + L
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  have hp : 0 < L := zpow_pos three_pos i
  have hs := endpoint_comparisons_of_axisCubeSandwich (Nat.pos_of_neZero d) hp hp
    (θ := 1) one_pos (by rw [one_mul]) (cube_isDomain z i).1.measurableSet hcube.ge hcube.le hf hfit
  have hosc : oscillationOn (cube z i) f = cubeOscillation (cube z i) i f := by
    unfold oscillationOn cubeOscillation
    rw [goodChild_normalizer]
  exact hosc ▸ hs.2

/-- For a good child, the affine slope and the oscillation at one scale above the child are
bounded, and the excess has three contributions: decay from the parent, the homogenization
errors, and the forcing. Here `k₀` is the step size from the one-step estimate. -/
theorem exists_goodChild_regularity (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ (k₀ : ℕ) (γ₀ Csl csl C : ℝ), 4 ≤ k₀ ∧ γ₀ ∈ Set.Ioc 0 (1 / 4) ∧
      1 ≤ Csl ∧ csl ∈ Set.Ioc 0 1 ∧ 1 ≤ C ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (Cδ : ℝ), 1 ≤ Cδ → ∀ (h : ℕ), k₀ + 1 ≤ h →
      ∀ (w : Window d) (j : Fin d → ℤ) (hj : j ∈ cellIndex d 0 h),
      ∀ (a : CoeffField d), IsUniformlyElliptic w.carrier a →
      (∀ᵐ x ∂volume.restrict w.carrier, symmPart (a x) = M.nu • (1 : Mat d)) →
      let v := childWindow h w j
      let R : Mat d := w.rot
      let σbar := AnomalousScaling.sigmaBar M
      let Q := fun i ↦ rotCube R v.centre i
      (∀ i ∈ Finset.Icc v.scale (w.scale - 1), ∃ H : Mat d, matTranspose H = -H ∧
        homogErrorS (1 / 32) R v.centre i (fun x ↦ a x - H) (σbar i) ≤ csl * (h : ℝ)⁻¹) →
      ∀ (u : H1Function w.carrier) (g : Vec d → Vec d), IsAdmissiblePair w a u g →
        normalizedSize σbar Cδ w.scale w.carrier u.toFun g ≤ 1 →
        let hV := rotCube_isDomain w.rot.2 v.centre v.scale
        let uV := u.restrict hV.1 (rotCube_child_subset hj (.inr rfl))
        let B := Q (v.scale + 1)
        vecNorm (affineSlope (Q v.scale) hV uV.toScalarL2) ≤ Csl ∧
        affineExcess (Q v.scale) u.toFun ≤ C * ((3 : ℝ) ^ (-((h : ℝ) / 4)) +
          (h : ℝ)⁻¹ + Cδ⁻¹) ∧
        (3 : ℝ) ^ (-v.scale) * normalizedL2On B (fun x ↦ u.toFun x - volumeAverage B u.toFun) ≤ C := by
  classical
  obtain ⟨k, hk, ε, hε, hε1, K, hK, hstep⟩ := exists_excessDecay_onestep d
  obtain ⟨A, hA, hit⟩ := iteration_lemma_provider d (NeZero.ne d)
  obtain ⟨_, _, hratio⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨γ₀, hγ₀, hratio⟩ := hratio cstar hcstar
  let θ : ℝ := 3 ^ (-(1 / 4 : ℝ))
  have hθ : θ ∈ Set.Ioo 0 1 :=
    ⟨Real.rpow_pos_of_pos three_pos _, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)⟩
  have hθz (i : ℤ) : θ ^ i = (3 : ℝ) ^ (-((i : ℝ) / 4)) := by
    dsimp only [θ]
    rw [← Real.rpow_mul_intCast three_pos.le]
    congr 1
    ring
  have hθk_eq : θ ^ k = (3 : ℝ) ^ (-((k : ℝ) / 4)) := by
    simpa only [zpow_natCast, Int.cast_natCast] using hθz (k : ℤ)
  have hθk : θ ^ k ∈ Set.Ioo 0 (3 / 5 : ℝ) := by
    refine ⟨pow_pos hθ.1 _, ?_⟩
    rw [hθk_eq]
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show -((k : ℝ) / 4) ≤ -1 from ?_)).trans_lt ?_
    · linarith only [show (4 : ℝ) ≤ k by exact_mod_cast hk]
    · rw [Real.rpow_neg_one]
      norm_num
  -- P bounds the initial oscillation after restricting from the parent to scale l - 1.
  -- D bounds the sum of forcing costs, in units of Cδ⁻¹.
  let P : ℝ := 3 ^ (1 + (d : ℝ) / 2)
  let D : ℝ := K * (2 / (1 - θ))
  let J : ℝ := endpointConst d 1
  let X : ℝ := A * ((k : ℝ) + 1) + A * K
  let O : ℝ := Real.exp X * (P + D)
  let T : ℝ := θ ^ (-(A * ((k : ℝ) + 1))) * Real.exp X
  let L : ℝ := T * (θ⁻¹ * (J * P) + K * P + (1 + K) * D)
  have hP : 0 ≤ P := Real.rpow_nonneg three_pos.le _
  have hD : 0 ≤ D := mul_nonneg (by positivity) (div_nonneg two_pos.le (sub_nonneg.2 hθ.2.le))
  have hJ : 0 ≤ J := zero_le_one.trans (one_le_endpointConst one_pos)
  have hO : 0 ≤ O := mul_nonneg (Real.exp_nonneg _) (add_nonneg hP hD)
  have hT : 0 ≤ T := mul_nonneg (Real.rpow_nonneg hθ.1.le _) (Real.exp_nonneg _)
  have hCsl : 1 ≤ 1 + J * O := le_add_of_nonneg_right (mul_nonneg hJ hO)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hCL : 1 ≤ 1 + 3 * O + L := by linarith only [hO, hL]
  refine ⟨k, γ₀, 1 + J * O, ε, 1 + 3 * O + L, hk, hγ₀, hCsl, ⟨hε, hε1⟩, hCL, ?_⟩
  intro γ M hM hγ Cδ hCδ h hh w j hj a ha _ v R σbar Q hgood u g hadm hN
  let z := v.centre
  let n := v.scale
  let m := w.scale - 1
  intro hV uV B
  have hn : n = w.scale - (h : ℤ) := rfl
  have hn1 : n + 1 < m := by omega
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hiH : (h : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hhR
  have hc : 0 ≤ (Cδ⁻¹ : ℝ) := inv_nonneg.2 (by positivity)
  have hc1 : Cδ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCδ
  have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := w.rot.2
  have hσ (i : ℤ) : 0 < σbar i := (Annealed.sigmaBar M i).2
  have hsub (i : ℤ) (hi : i ≤ m) : Q i ⊆ w.carrier :=
    rotCube_child_subset hj (.inl hi)
  have hfQ (i : ℤ) (hi : i ≤ m) : MemScalarL2 (Q i) u.toFun :=
    u.memL2.mono_measure (Measure.restrict_mono (hsub i hi) le_rfl)
  -- ABK's iteration uses axis-parallel cubes. The weak equation stays in physical coordinates.
  let f := fun y ↦ u.toFun (matVecMul R y)
  let U := cube z
  have hf (i : ℤ) (hi : i ≤ m) : MemScalarL2 (U i) f := by
    have hmp := measurePreserving_rigid_cube hR 0 z i
    simp only [zero_add, add_zero] at hmp
    exact (hfQ i hi).comp_measurePreserving hmp
  have hfit (i : ℤ) : ∃ (c : ℝ) (ξ : Vec d),
      ∀ hi : i ≤ m, IsAffineMinimizer (Q i) u.toFun c ξ ∧
        ξ = affineSlope (Q i) (rotCube_isDomain hR z i) ((hfQ i hi).toLp u.toFun) := by
    by_cases hi : i ≤ m
    · obtain ⟨c, hc⟩ := (eq_affineSlope_iff _ (rotCube_isDomain hR z i) ((hfQ i hi).toLp u.toFun) _).1 rfl
      exact ⟨c, _, fun _ ↦ ⟨(Schauder.isAffineMinimizer_congr_ae (hfQ i hi).coeFn_toLp c _).1 hc, rfl⟩⟩
    · exact ⟨0, 0, fun hi' ↦ (hi hi').elim⟩
  choose c ξ hξ using hfit
  have hfit' (i : ℤ) (hi : i ≤ m) := goodChild_fit_rotate hR z i u.toFun (hξ i hi).1
  have hparent : cubeOscillation w.carrier w.scale u.toFun ≤ 1 := by
    have h := (le_self_add (b := ENNReal.ofReal Cδ * sizeDelta σbar w.scale w.carrier g)).trans hN
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 (by simpa only [ENNReal.ofReal_one] using h)
  let δtop := sizeDelta σbar w.scale w.carrier g
  have hcost : ENNReal.ofReal Cδ * δtop ≤ 1 :=
    calc
      _ ≤ ENNReal.ofReal (cubeOscillation w.carrier w.scale u.toFun) + ENNReal.ofReal Cδ * δtop :=
        le_add_of_nonneg_left bot_le
      _ ≤ 1 := hN
  have hδtop : δtop ≠ ∞ := by
    intro ht
    rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hCδ)).ne'] at hcost
    exact (not_le_of_gt ENNReal.one_lt_top) hcost
  have hδbound : δtop.toReal ≤ Cδ⁻¹ := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hcost
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hCδ), ENNReal.toReal_one] at h
    rw [← mul_one Cδ⁻¹]
    exact (le_inv_mul_iff₀ (zero_lt_one.trans_le hCδ)).2 h
  have hforce (b : ℤ) :=
    sum_sizeDelta_le_top_of_diffusivityRatio (n := b) hσ (hγ.trans hγ₀.2) (show m ≤ w.scale by omega) Q
      (fun i hi ↦ hsub i (Finset.mem_Icc.1 hi).2)
      (fun i hi ↦ ((hratio γ M hM).2 hγ i w.scale (by have := (Finset.mem_Icc.1 hi).2; omega)).2.1)
      g hδtop
  let F := fun i ↦ K * (sizeDelta σbar i (Q i) g).toReal
  let S : ℝ := K * ε * (h : ℝ)⁻¹
  have hS0 : 0 ≤ S := by dsimp only [S]; positivity
  have hS : S ≤ K * (h : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (zero_le_one.trans hK) hε1) (by positivity)
  have hSK : S ≤ K := hS.trans (mul_le_of_le_one_right (by positivity) hiH)
  have hsumF (b : ℤ) : ∑ i ∈ Finset.Icc b m, F i ≤ D * Cδ⁻¹ := by
    dsimp only [F, D]
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hforce b).2.trans
      (mul_le_mul_of_nonneg_left hδbound (div_nonneg two_pos.le (sub_nonneg.2 hθ.2.le))))
      (zero_le_one.trans hK)
  have hsumS (b : ℤ) (hb : n ≤ b) : ∑ _ ∈ Finset.Icc b m, S ≤ K := by
    have hcard : (Finset.Icc b m).card ≤ h := by rw [Int.card_Icc]; omega
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ (h : ℝ) * (K * (h : ℝ)⁻¹) := mul_le_mul (by exact_mod_cast hcard) hS hS0 (by positivity)
      _ = K := by field_simp
  have hdecay (i : ℤ) (hni : n ≤ i) (him : i ≤ m) :
      affineExcess (U (i - (k : ℤ))) f ≤
        θ ^ k * affineExcess (U i) f +
          S * slopeMagnitude (matVecMul (matTranspose R) (ξ i)) + F i := by
    obtain ⟨H, hH, he⟩ := hgood i (Finset.mem_Icc.2 ⟨hni, him⟩)
    let ui := u.restrict (rotCube_isDomain hR z i).1 (hsub i him)
    have hsol := isDivFormWeakSolutionOn_restrict (rotCube_isDomain hR z i).1 (hsub i him) hadm.2
    have hδ := (hforce n).1 i (Finset.mem_Icc.2 ⟨hni, him⟩)
    let e := homogErrorS (1 / 32) R z i (fun x ↦ a x - H) (σbar i)
    have he0 : 0 ≤ e := homogErrorS_nonneg (by norm_num) ..
    have hsmall : e ≤ ε := he.trans (mul_le_of_le_one_right hε.le hiH)
    have he' : e ≤ ε * (h : ℝ)⁻¹ := he
    have hs := hstep R hR z i a (compare_isUniformlyElliptic_mono ha (hsub i him)) H hH
      σbar (hσ i) hsmall g (hadm.1.mono_measure (Measure.restrict_mono (hsub i him) le_rfl))
      ui hsol (c i) (ξ i) (hξ i him).1
    have hs' : ENNReal.ofReal (affineExcess (Q (i - (k : ℤ))) u.toFun) ≤
        ENNReal.ofReal (θ ^ k * affineExcess (Q i) u.toFun) +
          ENNReal.ofReal K * (ENNReal.ofReal (e * slopeMagnitude (ξ i)) + sizeDelta σbar i (Q i) g) := by
      rw [hθk_eq]
      exact hs
    have h1 := mul_nonneg (pow_nonneg hθ.1.le k) (affineExcess_nonneg (Q i) u.toFun)
    have h2 := mul_nonneg he0 (slopeMagnitude_nonneg (ξ i))
    have h3 := mul_nonneg (zero_le_one.trans hK)
      (add_nonneg h2 (ENNReal.toReal_nonneg (a := sizeDelta σbar i (Q i) g)))
    rw [← ENNReal.ofReal_toReal hδ, ← ENNReal.ofReal_add h2 ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (zero_le_one.trans hK), ← ENNReal.ofReal_add h1 h3] at hs'
    have hnorm : slopeMagnitude (matVecMul (matTranspose R) (ξ i)) = slopeMagnitude (ξ i) := by
      simp only [slopeMagnitude, ← vecNorm_eq_sqrt_vecNormSq,
        vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem hR)]
    rw [(hfit' (i - (k : ℤ)) (by omega)).2, (hfit' i him).2, hnorm]
    refine ((ENNReal.ofReal_le_ofReal_iff (add_nonneg h1 h3)).1 hs').trans ?_
    have heS : K * e ≤ S :=
      (mul_le_mul_of_nonneg_left he' (zero_le_one.trans hK)).trans_eq (by dsimp only [S]; ring)
    dsimp only [F]
    rw [mul_add, ← mul_assoc, ← add_assoc]
    gcongr
    exact slopeMagnitude_nonneg _
  have hosc (i : ℤ) : cubeOscillation (Q i) i u.toFun = cubeOscillation (U i) i f :=
    (reg_rotCube_oscillation_sizeDelta hR z i σbar u.toFun g).1
  have htop : cubeOscillation (U m) m f ≤ P := by
    rw [← hosc]
    have h := cubeOscillation_le_of_subset hR w.rot.2 (hsub m le_rfl) u.memL2
    have heq : (((w.scale : ℝ) - (m : ℝ)) * (d + 2) / 2) = 1 + (d : ℝ) / 2 := by
      dsimp only [m]
      push_cast
      ring
    rw [heq] at h
    exact h.trans (mul_le_of_le_one_right hP hparent)
  have htopE : affineExcess (U m) f ≤ J * P :=
    (le_add_of_nonneg_right (slopeMagnitude_nonneg _)).trans
      ((goodChild_axis_endpoints z m (hf m le_rfl) (hfit' m le_rfl).1).trans
        (mul_le_mul_of_nonneg_left htop hJ))
  -- The step is available even when its smaller cube is below b, so no scale is exceptional.
  have hiter (b : ℤ) (hbn : n ≤ b) (hbm : b < m) := by
    have hcomp (i : ℤ) (_ : i ≤ m) : ∃ x y : Vec d,
        (fun v ↦ x + v) '' openCubeSet (originCube d (i - 2)) ⊆ U i ∧
          U i ⊆ (fun v ↦ y + v) '' openCubeSet (originCube d i) :=
      ⟨z, z, compare_cube_mono z (by omega), subset_rfl⟩
    have hbase := hit k θ hθ hθk b m hbm U (fun i _ ↦ (cube_isDomain z i).1.measurableSet)
      (fun i _ ↦ compare_cube_mono z (by omega)) hcomp f (hf m le_rfl) ∅ (Finset.empty_subset _)
      (fun _ ↦ S) F (fun _ _ _ ↦ hS0) (fun _ _ _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      c (fun i ↦ matVecMul (matTranspose R) (ξ i)) (fun i hi ↦ (hfit' i hi).1)
      (fun i hbi him _ ↦ hdecay i (hbn.trans hbi) him)
    simpa only [Finset.card_empty, Nat.cast_zero, zero_add, mul_one] using hbase
  have hbound (b : ℤ) (hbn : n ≤ b) (hbm : b < m) :
      cubeOscillation (U b) b f ≤ O := by
    have h := (hiter b hbn hbm).1
    refine h.trans (mul_le_mul (Real.exp_le_exp.mpr ?_) (add_le_add htop ?_) ?_ (Real.exp_nonneg _))
    · exact add_le_add_right (mul_le_mul_of_nonneg_left (hsumS b hbn) hA.le) _
    · exact (hsumF b).trans (mul_le_of_le_one_right hD hc1)
    · apply add_nonneg
      · exact mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
      · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hslope := goodChild_axis_endpoints z n (hf n (by omega)) (hfit' n (by omega)).1
  have hξn : ξ n = affineSlope (Q n) hV uV.toScalarL2 := (hξ n (by omega)).2
  refine ⟨?_, ?_, ?_⟩
  · have hs : slopeMagnitude (matVecMul (matTranspose R) (ξ n)) ≤ J * O :=
      (le_add_of_nonneg_left (affineExcess_nonneg _ _)).trans
        (hslope.trans (mul_le_mul_of_nonneg_left (hbound n le_rfl (by omega)) hJ))
    rw [slopeMagnitude, ← vecNorm_eq_sqrt_vecNormSq,
      vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem hR), hξn] at hs
    exact hs.trans (le_add_of_nonneg_left zero_le_one)
  · have hresult := (hiter n le_rfl (by omega)).2 S (fun _ _ _ ↦ le_rfl)
    rw [← (hfit' n (by omega)).2]
    have heq : θ ^ (m - n) = θ⁻¹ * (3 : ℝ) ^ (-((h : ℝ) / 4)) := by
      rw [show m - n = -1 + (h : ℤ) by omega, zpow_add₀ hθ.1.ne', zpow_neg_one, hθz,
        Int.cast_natCast]
    rw [heq] at hresult
    let decay : ℝ := (3 : ℝ) ^ (-((h : ℝ) / 4))
    have hdecay0 : 0 ≤ decay := Real.rpow_nonneg three_pos.le _
    have hfront : θ ^ (-(A * ((k : ℝ) + 1))) *
        Real.exp (A * ((k : ℝ) + 1) + A * ∑ _ ∈ Finset.Icc n m, S) ≤ T := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (add_le_add_right (mul_le_mul_of_nonneg_left (hsumS n le_rfl) hA.le) _))
        (Real.rpow_nonneg hθ.1.le _)
    have hM : S * cubeOscillation (U m) m f ≤ K * (h : ℝ)⁻¹ * P :=
      mul_le_mul hS htop (mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)) (by positivity)
    have hF : (1 + S) * ∑ i ∈ Finset.Icc n m, F i ≤ (1 + K) * (D * Cδ⁻¹) :=
      mul_le_mul (add_le_add_right hSK _) (hsumF n)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg) (by positivity)
    have hE := mul_le_mul_of_nonneg_left htopE (mul_nonneg (inv_nonneg.2 hθ.1.le) hdecay0)
    have hsum0 : 0 ≤ ∑ i ∈ Finset.Icc n m, F i :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (zero_le_one.trans hK) ENNReal.toReal_nonneg
    have hmain0 := mul_nonneg (mul_nonneg (inv_nonneg.2 hθ.1.le) hdecay0) (affineExcess_nonneg (U m) f)
    have hmiddle0 := mul_nonneg hS0
      (show 0 ≤ cubeOscillation (U m) m f from mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _))
    have hbound' := mul_le_mul hfront (add_le_add (add_le_add hE hM) hF)
      (add_nonneg (add_nonneg hmain0 hmiddle0) (mul_nonneg (by positivity) hsum0)) hT
    refine (hresult.trans hbound').trans ?_
    have hh0 : 0 ≤ (h : ℝ)⁻¹ := by positivity
    change T * (θ⁻¹ * decay * (J * P) + K * (h : ℝ)⁻¹ * P + (1 + K) * (D * Cδ⁻¹)) ≤
      (1 + 3 * O + L) * (decay + (h : ℝ)⁻¹ + Cδ⁻¹)
    calc
      _ = T * ((θ⁻¹ * (J * P)) * decay + (K * P) * (h : ℝ)⁻¹ +
          ((1 + K) * D) * Cδ⁻¹) := by ring
      _ ≤ T * ((θ⁻¹ * (J * P)) * (decay + (h : ℝ)⁻¹ + Cδ⁻¹) +
          (K * P) * (decay + (h : ℝ)⁻¹ + Cδ⁻¹) +
          ((1 + K) * D) * (decay + (h : ℝ)⁻¹ + Cδ⁻¹)) := by gcongr <;> linarith only [hc, hh0, hdecay0]
      _ = L * (decay + (h : ℝ)⁻¹ + Cδ⁻¹) := by dsimp only [L]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hO]) (by positivity)
  · have h := hbound (n + 1) (by omega) hn1
    rw [← hosc] at h
    change (3 : ℝ) ^ (-n) * normalizedL2On (Q (n + 1))
      (fun x ↦ u.toFun x - volumeAverage (Q (n + 1)) u.toFun) ≤ _
    have heq : (3 : ℝ) ^ (-n) = 3 * (3 : ℝ) ^ (-(n + 1)) := by
      rw [show -n = 1 + -(n + 1) by omega, zpow_add₀ (three_ne_zero' ℝ), zpow_one]
    rw [heq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans
      (by linarith only [hL])

end AnomalousScaling.Weighted
