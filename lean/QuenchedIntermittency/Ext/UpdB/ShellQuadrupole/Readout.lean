module

public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.TestFunction
public import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Campanato

/-! # The affine slope as a pairing of the forcing with a truncated kernel

Step D3 of `sections/13-bshells.tex` (lines 214–216). If `ψ ∈ H¹₀(□₀)` solves `-Δψ = ∇·g` with
`|g| ≤ G`, then the affine slope of `ψ` on `□_{-j}` is, up to `C G`, the pairing of `-ω⁻¹ g` with
the kernel of the dipole truncated between the lengths `3^{-j-1}` and `1/3`. The equation is tested
with the difference of two truncated dipoles. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel
open QuenchedIntermittency.ShellGrowth SpontaneousStochasticity.Newton
open scoped ContDiff

namespace QuenchedIntermittency.ShellQuadrupole

variable {d : ℕ}

private theorem abs_integral_mul_le [NeZero d] {n : ℤ} {h S : Vec d → ℝ}
    (hh : MemLp h 2 (volume.restrict (cube (0 : Vec d) n))) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, |S x| ≤ K) :
    |∫ x in cube (0 : Vec d) n, h x * S x| ≤
      K * (((3 : ℝ) ^ n) ^ d * normalizedL2On (cube (0 : Vec d) n) h) := by
  have hU := isBox_cube (0 : Vec d) n
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) n)) :=
    isFiniteMeasure_restrict.2 hU.isBounded.measure_lt_top.ne
  have hv := hU.volume_toReal_pos
  have ha : MemLp (fun x ↦ |h x|) 2 (volume.restrict (cube (0 : Vec d) n)) := hh.norm
  have h1 : (∫ x in cube (0 : Vec d) n, |h x|) ≤
      ((3 : ℝ) ^ n) ^ d * normalizedL2On (cube (0 : Vec d) n) h := by
    have h2 := chain_abs_average_sub_le hU.isBounded.measure_lt_top.ne hv ha 0
    simp only [sub_zero] at h2
    have h3 : normalizedL2On (cube (0 : Vec d) n) (fun x ↦ |h x|) =
        normalizedL2On (cube (0 : Vec d) n) h := by simp only [normalizedL2On, sq_abs]
    have h4 := (le_abs_self _).trans h2
    rw [h3, volumeAverage, inv_mul_le_iff₀ hv, chain_volume_cube] at h4
    exact h4
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (f := fun x ↦ h x * S x) (g := fun x ↦ K * |h x|)
    ((ha.integrable one_le_two).const_mul K) (.of_forall fun x ↦ ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb x) (abs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h1 hK

/-- The weak equation tested with the readout function. -/
private theorem tested_equation {g : Vec d → Vec d} {ψ : H10Function (cube (0 : Vec d) 0)}
    (hU : IsOpen (cube (0 : Vec d) 0))
    (hψ : IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) 0) ψ.toH1Function g)
    {V : Vec d → ℝ} (hV : ContDiff ℝ ∞ V) (hc : HasCompactSupport V)
    (hs : tsupport V ⊆ cube (0 : Vec d) 0) :
    ∫ x in cube (0 : Vec d) 0, ψ.toH1Function.toFun x * ∑ b, coordDeriv b (coordDeriv b V) x =
      ∫ x in cube (0 : Vec d) 0, ∑ b, g x b * coordDeriv b V x := by
  have h := hψ (H10Function.ofContDiff hU hV hc hs)
  change (∫ x in cube (0 : Vec d) 0, vecDot (matVecMul (1 : Mat d) (ψ.toH1Function.grad x))
    (fun b ↦ coordDeriv b V x)) = -∫ x in cube (0 : Vec d) 0,
      vecDot (g x) (fun b ↦ coordDeriv b V x) at h
  simp only [show ∀ a : Vec d, matVecMul (1 : Mat d) a = a from Matrix.one_mulVec, vecDot] at h
  have h1 (b : Fin d) : ContDiff ℝ ∞ (coordDeriv b V) := contDiff_coordDeriv hV b
  have h1c (b : Fin d) : HasCompactSupport (coordDeriv b V) := hasCompactSupport_coordDeriv hc b
  have hw (b : Fin d) : (∫ x in cube (0 : Vec d) 0,
      ψ.toH1Function.toFun x * coordDeriv b (coordDeriv b V) x) =
        -∫ x in cube (0 : Vec d) 0, ψ.toH1Function.grad x b * coordDeriv b V x :=
    ψ.toH1Function.hasWeakGradient b _ (h1 b) (h1c b) ((tsupport_coordDeriv_subset _ b).trans hs)
  have hL2 {f : Vec d → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
      MemLp f 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (hf.memLp_of_hasCompactSupport hfc).restrict _
  have hm {f k : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (cube (0 : Vec d) 0)))
      (hk : MemLp k 2 (volume.restrict (cube (0 : Vec d) 0))) :
      Integrable (fun x ↦ f x * k x) (volume.restrict (cube (0 : Vec d) 0)) := hf.integrable_mul hk
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun b _ ↦ hm ψ.toH1Function.memL2
      (hL2 (contDiff_coordDeriv (h1 b) b).continuous (hasCompactSupport_coordDeriv (h1c b) b))]
  simp only [hw]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun b _ ↦
    hm (ψ.toH1Function.gradMemL2 b) (hL2 (h1 b).continuous (h1c b)), h, neg_neg]

/-- **The slope readout.** -/
theorem exists_slope_readout (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Vec d → Vec d) (G : ℝ), 0 ≤ G →
      MemVectorL2 (cube (0 : Vec d) 0) g → (∀ x, vecNorm (g x) ≤ G) →
      ∀ ψ : H10Function (cube (0 : Vec d) 0),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) 0) ψ.toH1Function g →
      ∀ (j : ℕ) (hψ : MemLp ψ.toH1Function.toFun 2
          (volume.restrict (cube (0 : Vec d) (-(j : ℤ))))) (i : Fin d),
        |newtonSphereArea d * affineSlope (cube (0 : Vec d) (-(j : ℤ)))
            (isBox_cube (0 : Vec d) (-(j : ℤ))).affineDomain (hψ.toLp _) i +
          ∫ x, ∑ b, g x b * (scaledKernel i b (j + 1) x - scaledKernel i b 1 x)| ≤ C * G := by
  obtain ⟨C₁, hC₁, hresp⟩ := exists_bounded_response d
  obtain ⟨M, hM, hS⟩ := exists_scaledSource_bound d
  refine ⟨2 * (M * (3 ^ d * 3) * C₁), by positivity, ?_⟩
  intro g G hG hg hb ψ hψ j hψj i
  obtain ⟨hval, -, hexc, -⟩ := hresp g G hG hg hb ψ hψ
  have hj := hexc j
  set u := ψ.toH1Function.toFun with hu
  set Q := cube (0 : Vec d) (-(j : ℤ)) with hQ
  set s := affineSlope Q (isBox_cube (0 : Vec d) (-(j : ℤ))).affineDomain (hψj.toLp _) with hs
  obtain ⟨c, hmin⟩ := affineMinimizer_toLp (isBox_cube (0 : Vec d) (-(j : ℤ))).affineDomain hψj
  have hd : 0 < d := NeZero.pos d
  have hn : (1 : ℤ) ≤ j + 1 := by omega
  have hopen := (compare_cube_domain (0 : Vec d) 0).1.isOpen
  have hopenQ := (compare_cube_domain (0 : Vec d) (-(j : ℤ))).1.isOpen
  have hQsub : Q ⊆ cube (0 : Vec d) 0 := compare_cube_mono _ (by omega)
  have h3j : (0 : ℝ) < 3 ^ j := by positivity
  -- small balls lie in the cubes
  have hball (n : ℤ) (x : Vec d) (hx : x ∉ cube (0 : Vec d) (-n)) :
      1 < (3 : ℝ) ^ (n + 1) * vecNorm x := by
    rw [compare_mem_cube] at hx
    push Not at hx
    obtain ⟨a, ha⟩ := hx
    have h1 := ha.trans_eq (by rw [Pi.zero_apply, sub_zero])
    have h2 := h1.trans (abs_apply_le_vecNorm x a)
    have h3 : (0 : ℝ) < 3 ^ n := by positivity
    rw [zpow_neg] at h2
    rw [zpow_add_one₀ three_ne_zero]
    have h4 := mul_le_mul_of_nonneg_left h2 h3.le
    have h5 : (3 : ℝ) ^ n * ((3 ^ n)⁻¹ / 2) = 1 / 2 := by field_simp
    linarith only [h4, h5]
  obtain ⟨hVc, hVs⟩ := readoutTest_support i hn
  have hVU : tsupport (readoutTest i (j + 1)) ⊆ cube (0 : Vec d) 0 := by
    intro x hx
    by_contra hxU
    have h1 := hball 0 x (by simpa only [neg_zero] using hxU)
    have h2 : vecNorm x ≤ 1 / 3 := hVs hx
    rw [zero_add, zpow_one] at h1
    linarith only [h1, h2]
  have heq := tested_equation hopen hψ (contDiff_readoutTest i (j + 1)) hVc hVU
  simp only [laplacian_readoutTest] at heq
  simp only [coordDeriv_readoutTest] at heq
  -- the kernel vanishes off the unit cube
  have hker : (∫ x in cube (0 : Vec d) 0,
      ∑ b, g x b * (scaledKernel i b (j + 1) x - scaledKernel i b 1 x)) =
        ∫ x, ∑ b, g x b * (scaledKernel i b (j + 1) x - scaledKernel i b 1 x) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      Finset.sum_eq_zero fun b _ ↦ ?_
    have h1 := hball 0 x (by simpa only [neg_zero] using hx)
    rw [zero_add] at h1
    have h2 := h1.trans_le
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hn) (vecNorm_nonneg x))
    rw [scaledKernel_of_gt i b h1, scaledKernel_of_gt i b h2, sub_self, mul_zero]
  have hcs (n : ℤ) : HasCompactSupport (scaledSource i n) :=
    hasCompactSupport_of_vecNorm (R := ((3 : ℝ) ^ n)⁻¹) fun x hx ↦
      scaledSource_of_gt i ((inv_lt_iff_one_lt_mul₀' (by positivity)).1 hx)
  have hSL (n : ℤ) (W : Set (Vec d)) : MemLp (scaledSource i n) 2 (volume.restrict W) :=
    ((continuous_scaledSource i n).memLp_of_hasCompactSupport (hcs n)).restrict _
  have hm {W : Set (Vec d)} {f k : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict W))
      (hk : MemLp k 2 (volume.restrict W)) :
      Integrable (fun x ↦ f x * k x) (volume.restrict W) := hf.integrable_mul hk
  have hsplit : (∫ x in cube (0 : Vec d) 0,
      u x * (scaledSource i (j + 1) x - scaledSource i 1 x)) =
        (∫ x in Q, u x * scaledSource i (j + 1) x) -
          ∫ x in cube (0 : Vec d) 0, u x * scaledSource i 1 x := by
    simp only [mul_sub]
    rw [integral_sub (hm ψ.toH1Function.memL2 (hSL _ _)) (hm ψ.toH1Function.memL2 (hSL _ _))]
    congr 1
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (f := fun x ↦ u x * scaledSource i (j + 1) x) hopen.measurableSet hQsub fun x hx ↦ ?_
    rw [scaledSource_of_gt i (hball j x hx.2), mul_zero]
  -- the affine part
  have haffc : Continuous (affineEval c s) := by unfold affineEval vecDot; fun_prop
  have haff : (∫ x in Q, affineEval c s x * scaledSource i (j + 1) x) =
      -(newtonSphereArea d * s i) := by
    rw [← integral_affine_mul_scaledSource hd i (j + 1) c s]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [scaledSource_of_gt i (hball j x hx), mul_zero]
  have haffL : MemLp (affineEval c s) 2 (volume.restrict Q) :=
    memLp_two_cube haffc _
  have hdiff : (∫ x in Q, u x * scaledSource i (j + 1) x) =
      (∫ x in Q, (u x - affineEval c s x) * scaledSource i (j + 1) x) -
        newtonSphereArea d * s i := by
    simp only [sub_mul]
    rw [integral_sub (hm hψj (hSL _ _)) (hm haffL (hSL _ _)), haff]
    ring
  have hb1 : |∫ x in Q, (u x - affineEval c s x) * scaledSource i (j + 1) x| ≤
      M * (3 ^ d * 3) * C₁ * G := by
    refine (abs_integral_mul_le (hψj.sub haffL) (by positivity) (hS i (j + 1))).trans ?_
    have hE : normalizedL2On Q (fun x ↦ u x - affineEval c s x) =
        (3 : ℝ) ^ (-(j : ℤ)) * affineExcessScaled (-(j : ℤ)) Q u := by
      rw [affineExcessScaled, ← mul_assoc, ← zpow_add₀ three_ne_zero, add_neg_cancel, zpow_zero,
        one_mul]
      exact hmin
    have h3 : ((3 : ℝ) ^ ((j : ℤ) + 1)) ^ d * (3 : ℝ) ^ ((j : ℤ) + 1) *
        (((3 : ℝ) ^ (-(j : ℤ))) ^ d * (3 : ℝ) ^ (-(j : ℤ))) = 3 ^ d * 3 := by
      rw [zpow_add_one₀ three_ne_zero, zpow_neg, zpow_natCast, mul_pow, inv_pow]
      field_simp
    calc _ = M * (((3 : ℝ) ^ ((j : ℤ) + 1)) ^ d * (3 : ℝ) ^ ((j : ℤ) + 1) *
          (((3 : ℝ) ^ (-(j : ℤ))) ^ d * (3 : ℝ) ^ (-(j : ℤ)))) *
            affineExcessScaled (-(j : ℤ)) Q u := by
          change M * _ * (_ * normalizedL2On Q (fun x ↦ u x - affineEval c s x)) = _
          rw [hE]
          ring
      _ ≤ M * (3 ^ d * 3) * (C₁ * G) := by
          rw [h3]
          exact mul_le_mul_of_nonneg_left hj (by positivity)
      _ = _ := by ring
  have hb2 : |∫ x in cube (0 : Vec d) 0, u x * scaledSource i 1 x| ≤
      M * (3 ^ d * 3) * C₁ * G := by
    refine (abs_integral_mul_le ψ.toH1Function.memL2 (by positivity) (hS i 1)).trans ?_
    rw [zpow_one, zpow_zero, one_pow, one_mul, mul_assoc (M * _)]
    exact mul_le_mul_of_nonneg_left hval (by positivity)
  rw [hsplit, hdiff, hker] at heq
  have hfin : newtonSphereArea d * s i +
      ∫ x, ∑ b, g x b * (scaledKernel i b (j + 1) x - scaledKernel i b 1 x) =
        (∫ x in Q, (u x - affineEval c s x) * scaledSource i (j + 1) x) -
          ∫ x in cube (0 : Vec d) 0, u x * scaledSource i 1 x := by
    rw [← heq]
    ring
  rw [hfin]
  refine (abs_sub _ _).trans ((add_le_add hb1 hb2).trans_eq ?_)
  ring

end QuenchedIntermittency.ShellQuadrupole
