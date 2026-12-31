module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Compare.FaceGeometry
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Seminorms
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.LocalStability.Chain.OneCube
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.CoarseGaugeCoeffField
import Algsuperdiff.Section4.Provider.ExcessDecay.AntisymmetricShift
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepSchauderBridge
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepWeylRepresentative

/-!
# Chains with small errors

AZ Lemma `l.loc.chain` (`sections/12-local-stability.tex:194-225`): the oscillations of a function
along concentric cubes `y + □_l`, on each of which it solves `-∇·b∇F = ∇·g_l` and the field is
close to a constant `σ_l I` up to a constant skew matrix `H_l`. The energy `‖s^{1/2}∇F‖²` is the
average of `∇F · b∇F`, the scalar `𝔥_{1/8}(F)` is `fracSeminorm` of the field `F e₀`, and
`g_l ∈ H^{1/8}` means `g_l ∈ L²` with `𝔥_{1/8}(g_l) < ∞`.
-/

public section

open MeasureTheory Homogenization InnerProductSpace
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn IsAffineMinimizer normalizedL2On
  affineExcessScaled)
open Algsuperdiff.Section4.Provider.ExcessDecay.Schauder (toEuc)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
  (vecDot_matVecMul_self_eq_zero_of_transpose_eq_neg)
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem chain_form_sub_le (A : Mat d) (p q : Vec d) {r : Vec d}
    (h : 0 ≤ vecDot (p + q) (matVecMul A (p + q))) (hr : r = p - q) :
    vecDot r (matVecMul A r) ≤ 2 * vecDot p (matVecMul A p) + 2 * vecDot q (matVecMul A q) := by
  subst hr
  change 0 ≤ dotProduct (p + q) (A.mulVec (p + q)) at h
  change dotProduct (p - q) (A.mulVec (p - q)) ≤
    2 * dotProduct p (A.mulVec p) + 2 * dotProduct q (A.mulVec q)
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct] at h ⊢
  linarith only [h]

/-- `‖s^{1/2}∇(u - w)‖² ≤ 2‖s^{1/2}∇u‖² + 2‖s^{1/2}∇w‖²`. -/
private theorem chain_energy_sub_le {U : Set (Vec d)} {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (u w : H1Function U) :
    Real.sqrt (volumeAverage U fun x ↦ vecDot ((u - w).grad x) (matVecMul (a x) ((u - w).grad x))) ≤
      2 * (Real.sqrt (volumeAverage U fun x ↦ vecDot (u.grad x) (matVecMul (a x) (u.grad x))) +
        Real.sqrt (volumeAverage U fun x ↦ vecDot (w.grad x) (matVecMul (a x) (w.grad x)))) := by
  obtain ⟨-, lam, hlam, hae⟩ := id ha
  have hint : ∀ v : H1Function U,
      IntegrableOn (fun x ↦ vecDot (v.grad x) (matVecMul (a x) (v.grad x))) U := fun v ↦
    integrableOn_vecDot_of_memVectorL2 v.grad_memVectorL2
      (compare_memVectorL2_flux ha v.grad_memVectorL2)
  have hpos : ∀ v : H1Function U,
      0 ≤ volumeAverage U fun x ↦ vecDot (v.grad x) (matVecMul (a x) (v.grad x)) := fun v ↦ by
    refine mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae ?_)
    filter_upwards [hae] with x hx
    exact le_trans (mul_nonneg hlam.le (vecNormSq_nonneg _)) (hx _)
  have h : volumeAverage U (fun x ↦ vecDot ((u - w).grad x) (matVecMul (a x) ((u - w).grad x))) ≤
      2 * volumeAverage U (fun x ↦ vecDot (u.grad x) (matVecMul (a x) (u.grad x))) +
        2 * volumeAverage U (fun x ↦ vecDot (w.grad x) (matVecMul (a x) (w.grad x))) := by
    have key : ∫ x in U, vecDot ((u - w).grad x) (matVecMul (a x) ((u - w).grad x)) ≤
        2 * (∫ x in U, vecDot (u.grad x) (matVecMul (a x) (u.grad x))) +
          2 * ∫ x in U, vecDot (w.grad x) (matVecMul (a x) (w.grad x)) := by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hint u).const_mul 2) ((hint w).const_mul 2)]
      refine integral_mono_ae (hint (u - w)) (((hint u).const_mul 2).add ((hint w).const_mul 2)) ?_
      refine hae.mono fun x hx ↦ ?_
      exact chain_form_sub_le (a x) (u.grad x) (w.grad x)
        (le_trans (mul_nonneg hlam.le (vecNormSq_nonneg _)) (hx (u.grad x + w.grad x)))
        (by rw [H1Function.sub_grad])
    unfold volumeAverage
    refine (mul_le_mul_of_nonneg_left key (inv_nonneg.2 ENNReal.toReal_nonneg)).trans_eq ?_
    ring
  have hu := Real.sq_sqrt (hpos u)
  have hw := Real.sq_sqrt (hpos w)
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith only [h, hu, hw, mul_nonneg (Real.sqrt_nonneg (volumeAverage U fun x ↦
    vecDot (u.grad x) (matVecMul (a x) (u.grad x)))) (Real.sqrt_nonneg (volumeAverage U fun x ↦
    vecDot (w.grad x) (matVecMul (a x) (w.grad x)))), sq_nonneg (Real.sqrt (volumeAverage U
    fun x ↦ vecDot (u.grad x) (matVecMul (a x) (u.grad x)))), sq_nonneg (Real.sqrt
    (volumeAverage U fun x ↦ vecDot (w.grad x) (matVecMul (a x) (w.grad x))))]

/-- The oscillations along a chain, given the distances to harmonic functions: Lemma
`l.two.chain`(a) and `(e.two.pyth)` (`12:224`). -/
private theorem chain_oscillation_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (l₀ l₁ : ℤ), l₀ < l₁ → ∀ F : Vec d → ℝ,
      MemLp F 2 (volume.restrict (cube y l₁)) → ∀ v : ℤ → Vec d → ℝ,
      (∀ l ∈ Finset.Ioc l₀ (l₁ - 2), HarmonicOnNhd (v l ∘ toEuc.symm) (toEuc '' cube y l)) →
      (∀ l ∈ Finset.Ioc l₀ (l₁ - 2),
        MemLp (fun x ↦ F x - v l x) 2 (volume.restrict (cube y l))) →
      ∀ l ∈ Finset.Icc l₀ l₁, cubeOscillation (cube y l) l F ≤
        C * (cubeOscillation (cube y l₁) l₁ F +
          ∑ l ∈ Finset.Ioc l₀ (l₁ - 2),
            (3 : ℝ) ^ (-l) * normalizedL2On (cube y l) (fun x ↦ F x - v l x)) := by
  obtain ⟨CA, hCA, HA⟩ := AnomalousScaling.TwoLevel.exists_cube_chain_bound_real d
  set Θ : ℝ := (3 : ℝ) ^ 2 * Real.sqrt (((3 : ℝ) ^ 2) ^ d) with hΘ
  have hΘ0 : 0 ≤ Θ := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  refine ⟨(2 * CA + 14) * (Θ + 1) + 2 * CA + Θ, by positivity,
    fun y l₀ l₁ hlt F hF v hharm hFv l hl ↦ ?_⟩
  obtain ⟨hl₀, hl₁⟩ := Finset.mem_Icc.1 hl
  have hmem : ∀ k : ℤ, k ≤ l₁ → MemLp F 2 (volume.restrict (cube y k)) := fun k hk ↦
    hF.mono_measure (Measure.restrict_mono (compare_cube_mono y hk) le_rfl)
  have hM0 : ∀ k : ℤ, 0 ≤ cubeOscillation (cube y k) k F := fun k ↦
    mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  set δ : ℤ → ℝ := fun k ↦ (3 : ℝ) ^ (-k) * normalizedL2On (cube y k) (fun x ↦ F x - v k x)
    with hδ
  have hδ0 : ∀ k, 0 ≤ δ k := fun k ↦ mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  set S := ∑ k ∈ Finset.Ioc l₀ (l₁ - 2), δ k with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ hδ0 k
  set M := cubeOscillation (cube y l₁) l₁ F with hM
  have hM1 : 0 ≤ M := hM0 l₁
  -- volume comparison within two scales of the top
  have hvol : ∀ k : ℤ, l₁ - 2 ≤ k → k ≤ l₁ → cubeOscillation (cube y k) k F ≤ Θ * M := by
    intro k hk hk1
    have h := AnomalousScaling.TwoLevel.cubeOscillation_le_of_subset_box (AnomalousScaling.TwoLevel.isBox_cube y l₁)
      (AnomalousScaling.TwoLevel.isBox_cube y k) (compare_cube_mono y hk1) hF
    have hv : ∀ j : ℤ, (volume (cube y j)).toReal = ((3 : ℝ) ^ j) ^ d := fun j ↦ by
      rw [cube, measure_vadd, volume_openCubeSet_toReal]
      rfl
    rw [hv, hv, ← div_pow, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), ← hM] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hM1)
    have h3 : (3 : ℝ) ^ (l₁ - k) ≤ 3 ^ 2 := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    exact mul_le_mul h3 (Real.sqrt_le_sqrt (pow_le_pow_left₀ (zpow_nonneg three_pos.le _) h3 _))
      (Real.sqrt_nonneg _) (by positivity)
  have hfinal : ∀ X : ℝ, X ≤ (2 * CA + 14) * (Θ * M) + 2 * CA * S ∨ X ≤ Θ * M →
      X ≤ ((2 * CA + 14) * (Θ + 1) + 2 * CA + Θ) * (M + S) := by
    intro X hX
    have hCA0 : 0 ≤ CA := zero_le_one.trans hCA
    have h1 : 0 ≤ (2 * CA + 14) * M := mul_nonneg (by linarith only [hCA0]) hM1
    have h2 : 0 ≤ (2 * CA + 14) * (Θ + 1) * S := by positivity
    have h3 : 0 ≤ 2 * CA * M := mul_nonneg (by linarith only [hCA0]) hM1
    have h4 : 0 ≤ Θ * M := mul_nonneg hΘ0 hM1
    have h5 : 0 ≤ Θ * S := mul_nonneg hΘ0 hS0
    have h6 : 0 ≤ 2 * CA * S := mul_nonneg (by linarith only [hCA0]) hS0
    have h7 : 0 ≤ (2 * CA + 14) * (Θ * M) := mul_nonneg (by linarith only [hCA0]) h4
    rcases hX with h | h <;> linarith only [h, h1, h2, h3, h4, h5, h6, h7]
  refine hfinal _ ?_
  rcases le_or_gt (l₁ - 2) l with htop | htop
  · exact .inr (hvol l htop hl₁)
  left
  set t := l₁ - 2 with ht
  have htl : t ≤ l₁ := by omega
  have hIoc : Finset.Ioc l t ⊆ Finset.Ioc l₀ t := Finset.Ioc_subset_Ioc_left hl₀
  have hchain := HA y l t htop F (hmem t htl) v (fun k hk ↦ hharm k (hIoc hk))
    (fun k hk ↦ hFv k (hIoc hk))
  -- the affine fits at the two ends
  have hfit : ∀ (k : ℤ) (hk : k ≤ l₁),
      let g := affineSlope (cube y k) (AnomalousScaling.TwoLevel.isBox_cube y k).affineDomain
        ((hmem k hk).toLp F)
      affineExcessScaled k (cube y k) F ^ 2 + vecNormSq g / 192 ≤
          cubeOscillation (cube y k) k F ^ 2 ∧
        cubeOscillation (cube y k) k F ^ 2 ≤
          affineExcessScaled k (cube y k) F ^ 2 + vecNormSq g / 12 := by
    intro k hk g
    obtain ⟨_, hmin⟩ := AnomalousScaling.TwoLevel.affineMinimizer_toLp
      (AnomalousScaling.TwoLevel.isBox_cube y k).affineDomain (hmem k hk)
    exact AnomalousScaling.TwoLevel.two_pyth (AnomalousScaling.TwoLevel.isBox_cube y k) (hmem k hk) hmin
  have hlow := (hfit l hl₁).2
  have hhigh := (hfit t htl).1
  set gl := affineSlope (cube y l) (AnomalousScaling.TwoLevel.isBox_cube y l).affineDomain
    ((hmem l hl₁).toLp F) with hgl
  set gt := affineSlope (cube y t) (AnomalousScaling.TwoLevel.isBox_cube y t).affineDomain
    ((hmem t htl).toLp F) with hgt
  have hE0 : ∀ k : ℤ, 0 ≤ affineExcessScaled k (cube y k) F := fun k ↦
    mul_nonneg (zpow_nonneg three_pos.le _)
      (Algsuperdiff.Section4.Support.affineExcessRaw_nonneg _ _)
  have hMt := hvol t le_rfl htl
  have hEt : affineExcessScaled t (cube y t) F ≤ cubeOscillation (cube y t) t F := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (hM0 t) (le_trans ?_ hhigh)
    exact le_add_of_nonneg_right (div_nonneg (vecNormSq_nonneg _) (by norm_num))
  have hgtM : vecNorm gt ≤ 14 * cubeOscillation (cube y t) t F := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (hM0 t)) ?_
    rw [Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq]
    nlinarith only [hhigh, sq_nonneg (affineExcessScaled t (cube y t) F),
      sq_nonneg (cubeOscillation (cube y t) t F)]
  have hMl : cubeOscillation (cube y l) l F ≤
      affineExcessScaled l (cube y l) F + vecNorm gl := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (add_nonneg (hE0 l) (vecNorm_nonneg _))
      (hlow.trans ?_)
    rw [← Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq]
    nlinarith only [mul_nonneg (hE0 l) (vecNorm_nonneg gl), sq_nonneg (vecNorm gl)]
  have htri : vecNorm gl ≤ vecNorm (gl - gt) + vecNorm gt := by
    have h := norm_le_norm_sub_add (WithLp.toLp 2 gl : EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 gt)
    exact h
  have hEl : affineExcessScaled l (cube y l) F ≤
      ∑ k ∈ Finset.Icc l t, affineExcessScaled k (cube y k) F :=
    Finset.single_le_sum (fun k _ ↦ hE0 k) (Finset.mem_Icc.2 ⟨le_rfl, htop.le⟩)
  have hsum : ∑ k ∈ Finset.Ioc l t, δ k ≤ S :=
    Finset.sum_le_sum_of_subset_of_nonneg hIoc fun k _ _ ↦ hδ0 k
  have hdiff0 : 0 ≤ vecNorm (gl - gt) := vecNorm_nonneg _
  have hsum0 : 0 ≤ ∑ k ∈ Finset.Icc l t, affineExcessScaled k (cube y k) F :=
    Finset.sum_nonneg fun k _ ↦ hE0 k
  have hmain := hchain.trans (mul_le_mul_of_nonneg_left (add_le_add hEt hsum)
    (zero_le_one.trans hCA))
  have hCA0 : 0 ≤ CA := zero_le_one.trans hCA
  have h1 := mul_le_mul_of_nonneg_left hMt (show 0 ≤ 2 * CA + 14 by linarith only [hCA0])
  have h2 := mul_nonneg hCA0 (hM0 t)
  linarith only [hMl, htri, hEl, hmain, hgtM, h1, h2, hdiff0, hsum0]

/-- **AZ Lemma `l.loc.chain`** (chains with small errors), `12:194-225`. -/
theorem exists_loc_chain (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ ca C : ℝ, ∃ N : ℕ, 0 < ca ∧ ca ≤ 1 ∧ 0 < C ∧
      ∀ (y : Vec d) (l₀ l₁ : ℤ), l₀ < l₁ → ∀ b : CoeffField d,
      IsUniformlyElliptic (cube y l₁) b → ∀ (F : H1Function (cube y l₁)) (σ : ℤ → ℝ)
        (H : ℤ → Mat d) (g : ℤ → Vec d → Vec d),
      (∀ l ∈ Finset.Icc l₀ l₁, 0 < σ l) →
      (∀ l ∈ Finset.Ico l₀ l₁, σ l / σ (l + 1) ∈ Set.Icc (1 / 3 : ℝ) 3) →
      (∀ l ∈ Finset.Icc l₀ l₁, matTranspose (H l) = -H l) →
      (∀ l ∈ Finset.Icc l₀ l₁, MemVectorL2 (cube y l) (g l)) →
      (∀ l ∈ Finset.Icc l₀ l₁, fracSeminorm (1 / 8) (cube y l) (g l) ≠ ∞) →
      (∀ l, l₀ ≤ l → ∀ hl : l ≤ l₁, IsDivFormWeakSolutionOn b (cube y l)
        (F.restrict (compare_cube_domain y l).1.isOpen (compare_cube_mono y hl)) (g l)) →
      ∀ e D : ℤ → ℝ,
      (∀ l, e l = homogErrorS (1 / 32) 1 y l (fun x ↦ b x - H l) (σ l)) →
      (∀ l, D l = (σ l)⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * l) *
        (fracSeminorm (1 / 8) (cube y l) (g l)).toReal)) →
      (∀ l ∈ Finset.Icc l₀ l₁,
        ENNReal.ofReal (cubeOscillation (cube y l) l F.toFun) +
            ENNReal.ofReal ((3 : ℝ) ^ (-(7 / 8 : ℝ) * l)) *
              fracSeminorm (1 / 8) (cube y l) (fun x ↦ Pi.single 0 (F.toFun x)) ≤
          ENNReal.ofReal (C * (1 + e l) ^ N *
            ((Real.sqrt (σ l))⁻¹ * Real.sqrt (volumeAverage (cube y l)
              fun x ↦ vecDot (F.grad x) (matVecMul (b x) (F.grad x))) + D l)) ∧
        Real.sqrt (volumeAverage (cube y (l - 2))
            fun x ↦ vecDot (F.grad x) (matVecMul (b x) (F.grad x))) ≤
          C * (1 + e l) ^ N * Real.sqrt (σ l) *
            (cubeOscillation (cube y l) l F.toFun + D l)) ∧
      (∑ l ∈ Finset.Icc l₀ l₁, e l ≤ ca →
        cubeOscillation (cube y l₀) l₀ F.toFun ≤
          C * (cubeOscillation (cube y l₁) l₁ F.toFun + ∑ l ∈ Finset.Icc l₀ l₁, D l)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := exists_chain_oscillation_le_energy d
  obtain ⟨C₂, hC₂, H₂⟩ := exists_chain_energy_le_oscillation d
  obtain ⟨C₃, hC₃, H₃⟩ := exists_chain_dirichlet d
  obtain ⟨C₄, hC₄, H₄⟩ := exists_chain_harmonic d hd
  obtain ⟨C₅, hC₅, H₅⟩ := chain_oscillation_le d
  -- the constants of the one-step bound, with all errors at most one
  set A : ℝ := C₄ * 2 * (C₂ * 2 ^ 6 * 3 + C₃ * 2) with hA
  set K : ℝ := 8 * C₃ + 9 * A + 1 with hK
  have hA0 : 0 < A := by positivity
  have hK0 : 0 < K := by positivity
  set ca : ℝ := min 1 (2 * (C₅ * K))⁻¹ with hca
  have hca0 : 0 < ca := lt_min one_pos (by positivity)
  set C : ℝ := C₁ + C₂ + 4 * C₅ * K with hC
  have hC0 : 0 < C := by positivity
  refine ⟨ca, C, 6, hca0, min_le_left _ _, hC0, ?_⟩
  intro y l₀ l₁ hlt b hb F σ H g hσ hratio hskew hg hfin hsol e D he hD
  -- the estimates on each cube, for the field `b - H_l`
  have hopen : ∀ k : ℤ, IsOpen (cube y k) := fun k ↦ (compare_cube_domain y k).1.isOpen
  have hone : ∀ k : ℤ, rotCube (1 : Mat d) y k = cube y k := fun k ↦ compare_rotCube_one y k
  have hsub : ∀ k : ℤ, k ≤ l₁ → rotCube (1 : Mat d) y k ⊆ cube y l₁ := fun k hk ↦
    (hone k).symm ▸ compare_cube_mono y hk
  have hropen : ∀ k : ℤ, IsOpen (rotCube (1 : Mat d) y k) := fun k ↦ (hone k).symm ▸ hopen k
  set u : ∀ k : ℤ, k ≤ l₁ → H1Function (rotCube (1 : Mat d) y k) :=
    fun k hk ↦ F.restrict (hropen k) (hsub k hk) with hu
  have hsymm : ∀ (k : ℤ), k ∈ Finset.Icc l₀ l₁ → ∀ (x v : Vec d),
      vecDot v (matVecMul (b x - H k) v) = vecDot v (matVecMul (b x) v) := fun k hk x v ↦ by
    have h0 := vecDot_matVecMul_self_eq_zero_of_transpose_eq_neg (hskew k hk) v
    have h1 : matVecMul (b x - H k) v = matVecMul (b x) v - matVecMul (H k) v := sub_matVecMul ..
    rw [h1]
    change dotProduct v (matVecMul (b x) v - matVecMul (H k) v) = _
    change dotProduct v (matVecMul (H k) v) = 0 at h0
    rw [dotProduct_sub, h0, sub_zero]
    rfl
  have hell : ∀ k ∈ Finset.Icc l₀ l₁,
      IsUniformlyElliptic (rotCube 1 y k) (fun x ↦ b x - H k) := fun k hk ↦ by
    have : IsFiniteMeasure (volume.restrict (rotCube (1 : Mat d) y k)) :=
      isFiniteMeasure_restrict.2 (rotCube_isDomain (one_mem _) y k).2.1.measure_lt_top.ne
    have hneg : matTranspose (-H k) = -(-H k) := by
      rw [show matTranspose (-H k) = -matTranspose (H k) from Matrix.transpose_neg _, hskew k hk]
    have h := (compare_isUniformlyElliptic_mono hb
      (hsub k (Finset.mem_Icc.1 hk).2)).add_constant_skew hneg
    simpa only [← sub_eq_add_neg] using h
  have heq : ∀ k (hk : k ∈ Finset.Icc l₀ l₁),
      IsDivFormWeakSolutionOn (fun x ↦ b x - H k) (rotCube 1 y k)
        (u k (Finset.mem_Icc.1 hk).2) (g k) := fun k hk ↦ by
    obtain ⟨hk₀, hk₁⟩ := Finset.mem_Icc.1 hk
    refine Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_sub_const_of_skew
      (hskew k hk) ?_
    have transfer : ∀ (V : Set (Vec d)) (_ : V = cube y k) (hV : IsOpen V)
        (hVs : V ⊆ cube y l₁), IsDivFormWeakSolutionOn b V (F.restrict hV hVs) (g k) := by
      rintro V rfl hV hVs
      exact hsol k hk₀ hk₁
    exact transfer _ (hone k) _ _
  have hg' : ∀ k ∈ Finset.Icc l₀ l₁, MemVectorL2 (rotCube 1 y k) (g k) ∧
      fracSeminorm (1 / 8) (rotCube 1 y k) (g k) ≠ ∞ := fun k hk ↦ by
    rw [hone]
    exact ⟨hg k hk, hfin k hk⟩
  have he0 : ∀ k, 0 ≤ e k := fun k ↦ (he k).symm ▸ homogErrorS_nonneg (by norm_num) ..
  have hD0 : ∀ k ∈ Finset.Icc l₀ l₁, 0 ≤ D k := fun k hk ↦ by
    rw [hD k]
    exact mul_nonneg (inv_nonneg.2 (hσ k hk).le)
      (mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg)
  have hM0 : ∀ k : ℤ, 0 ≤ cubeOscillation (cube y k) k F.toFun := fun k ↦
    mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  -- the second inequality of (a)
  have hcacc : ∀ k ∈ Finset.Icc l₀ l₁,
      Real.sqrt (volumeAverage (cube y (k - 2))
          fun x ↦ vecDot (F.grad x) (matVecMul (b x) (F.grad x))) ≤
        C₂ * (1 + e k) ^ 6 * Real.sqrt (σ k) *
          (cubeOscillation (cube y k) k F.toFun + D k) := fun k hk ↦ by
    have h := H₂ y k _ (hell k hk) (σ k) (hσ k hk) (g k) (hg' k hk).1 (hg' k hk).2 _ (heq k hk)
    simp only [hu, H1Function.restrict, hsymm k hk] at h
    rwa [hone, ← he, ← hD] at h
  refine ⟨fun k hk ↦ ⟨?_, ?_⟩, fun hsmall ↦ ?_⟩
  · have h := H₁ y k _ (hell k hk) (σ k) (hσ k hk) (g k) (hg' k hk).1 (hg' k hk).2 _ (heq k hk)
    simp only [hu, H1Function.restrict, hsymm k hk] at h
    rw [hone, ← he, ← hD] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ?_))
    · refine mul_le_mul (by rw [hC]; linarith only [hC₂, mul_pos hC₅ hK0])
        (pow_le_pow_right₀ (by linarith only [he0 k]) (by norm_num))
        (pow_nonneg (by linarith only [he0 k]) _) hC0.le
    · exact add_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (hD0 k hk)
  · refine (hcacc k hk).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by rw [hC]; linarith only [hC₁, mul_pos hC₅ hK0])
        (pow_nonneg (by linarith only [he0 k]) _)) (Real.sqrt_nonneg _))
      (add_nonneg (hM0 k) (hD0 k hk)))
  -- (b): the distance to a harmonic function on each cube
  have hsmall1 : ∀ k ∈ Finset.Icc l₀ l₁, e k ≤ 1 := fun k hk ↦
    (Finset.single_le_sum (fun j _ ↦ he0 j) hk).trans (hsmall.trans (min_le_left _ _))
  have hstep : ∀ k ∈ Finset.Ioc l₀ (l₁ - 2), ∃ v : Vec d → ℝ,
      HarmonicOnNhd (v ∘ toEuc.symm) (toEuc '' cube y k) ∧
      MemLp (fun x ↦ F.toFun x - v x) 2 (volume.restrict (cube y k)) ∧
      (3 : ℝ) ^ (-k) * normalizedL2On (cube y k) (fun x ↦ F.toFun x - v x) ≤
        K * (e k * cubeOscillation (cube y (k + 2)) (k + 2) F.toFun + D k + D (k + 2)) := by
    intro k hk
    obtain ⟨hk₀, hk₂⟩ := Finset.mem_Ioc.1 hk
    have hk1 : k ≤ l₁ := by omega
    have hkI : k ∈ Finset.Icc l₀ l₁ := Finset.mem_Icc.2 ⟨hk₀.le, hk1⟩
    have hk1I : k + 1 ∈ Finset.Icc l₀ l₁ := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hk2I : k + 2 ∈ Finset.Icc l₀ l₁ := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hσk := hσ k hkI
    have hdom := rotCube_isDomain (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) y k
    have : IsFiniteMeasure (volume.restrict (rotCube (1 : Mat d) y k)) :=
      isFiniteMeasure_restrict.2 hdom.2.1.measure_lt_top.ne
    set a : CoeffField d := fun x ↦ b x - H k with ha
    obtain ⟨z, hz, hzE, hzL⟩ := H₃ y k a (hell k hkI) (σ k) hσk (g k) (hg' k hkI).1 (hg' k hkI).2
    have hhom : IsDivFormWeakSolutionOn a (rotCube 1 y k)
        (u k hk1 - z.toH1Function) 0 := by
      intro φ
      have h1 := heq k hkI φ
      have h2 := hz φ
      have hint : ∀ w : H1Function (rotCube (1 : Mat d) y k),
          IntegrableOn (fun x ↦ vecDot (matVecMul (a x) (w.grad x)) (φ.toH1Function.grad x))
            (rotCube 1 y k) := fun w ↦
        integrableOn_vecDot_of_memVectorL2
          (compare_memVectorL2_flux (hell k hkI) w.grad_memVectorL2)
          φ.toH1Function.grad_memVectorL2
      have hpt : ∀ x, vecDot (matVecMul (a x) ((u k hk1 - z.toH1Function).grad x))
            (φ.toH1Function.grad x) =
          vecDot (matVecMul (a x) ((u k hk1).grad x)) (φ.toH1Function.grad x) -
            vecDot (matVecMul (a x) (z.toH1Function.grad x)) (φ.toH1Function.grad x) := fun x ↦ by
        have hs : (u k hk1 - z.toH1Function).grad x =
            (u k hk1).grad x - z.toH1Function.grad x := by rw [H1Function.sub_grad]
        rw [hs]
        change dotProduct ((a x).mulVec ((u k hk1).grad x - z.toH1Function.grad x)) _ = _
        rw [Matrix.mulVec_sub, sub_dotProduct]
        rfl
      have h0 : ∫ x in rotCube 1 y k,
          vecDot ((0 : Vec d → Vec d) x) (φ.toH1Function.grad x) = 0 :=
        integral_eq_zero_of_ae (.of_forall fun x ↦ by simp [vecDot])
      rw [h0, neg_zero]
      simp only [hpt]
      rw [integral_sub (hint _) (hint _), h1, h2, sub_self]
    obtain ⟨w, hw, hwu⟩ := H₄ y k a (hell k hkI) (σ k) hσk _ hhom
    obtain ⟨v, hv, hvae⟩ :=
      Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.exists_harmonicRepresentative_full
        (hropen k) hw
    have hvw : v =ᵐ[volume.restrict (rotCube 1 y k)] w.toFun := by
      filter_upwards [ae_restrict_of_ae hvae, ae_restrict_mem (hropen k).measurableSet]
        with x hx hmem
      rw [hx, Set.indicator_of_mem hmem]
    -- the energy of `F - F_l`
    have hE := hcacc (k + 2) hk2I
    rw [show k + 2 - 2 = k by ring, ← hone k] at hE
    have hEu : Real.sqrt (volumeAverage (rotCube 1 y k) fun x ↦
          vecDot ((u k hk1).grad x) (matVecMul (a x) ((u k hk1).grad x))) =
        Real.sqrt (volumeAverage (rotCube 1 y k)
          fun x ↦ vecDot (F.grad x) (matVecMul (b x) (F.grad x))) := by
      simp only [hu, ha, H1Function.restrict, hsymm k hkI]
    have hsub' := chain_energy_sub_le (hell k hkI) (u k hk1) z.toH1Function
    rw [hEu] at hsub'
    have hDk' : D k = (σ k)⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * k) *
        (fracSeminorm (1 / 8) (rotCube 1 y k) (g k)).toReal) := by rw [hone, hD]
    have hek' : e k = homogErrorS (1 / 32) 1 y k a (σ k) := he k
    rw [← hek', ← hDk'] at hzE hzL
    set s := Real.sqrt (σ k) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 hσk
    have hσ2 : Real.sqrt (σ (k + 2)) ≤ 3 * s := by
      have h1 := (hratio k (Finset.mem_Ico.2 ⟨hk₀.le, by omega⟩)).1
      have h2 := (hratio (k + 1) (Finset.mem_Ico.2 ⟨by omega, by omega⟩)).1
      rw [show k + 1 + 1 = k + 2 by ring] at h2
      rw [le_div_iff₀ (hσ _ hk1I)] at h1
      rw [le_div_iff₀ (hσ _ hk2I)] at h2
      rw [Real.sqrt_le_left (by positivity), mul_pow, hs, Real.sq_sqrt hσk.le]
      linarith only [h1, h2]
    set M := cubeOscillation (cube y (k + 2)) (k + 2) F.toFun with hM
    have hMk : 0 ≤ M := hM0 _
    have hDk := hD0 k hkI
    have hDk2 := hD0 (k + 2) hk2I
    have hek := he0 k
    have hek1 := hsmall1 k hkI
    have hpow : ∀ (j : ℤ), j ∈ Finset.Icc l₀ l₁ → ∀ n : ℕ, (1 + e j) ^ n ≤ 2 ^ n := fun j hj n ↦
      pow_le_pow_left₀ (by linarith only [he0 j]) (by linarith only [hsmall1 j hj]) n
    have hEF : Real.sqrt (volumeAverage (rotCube 1 y k)
          fun x ↦ vecDot (F.grad x) (matVecMul (b x) (F.grad x))) ≤
        C₂ * 2 ^ 6 * (3 * s) * (M + D (k + 2)) := by
      refine hE.trans (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
        (hpow _ hk2I 6) hC₂.le) hσ2 (Real.sqrt_nonneg _) (by positivity))
        (add_nonneg hMk hDk2))
    have hEz : Real.sqrt (volumeAverage (rotCube 1 y k) fun x ↦
          vecDot (z.toH1Function.grad x) (matVecMul (a x) (z.toH1Function.grad x))) ≤
        C₃ * 2 * s * D k := by
      refine hzE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hek1]) hC₃.le) hs0.le) hDk)
    have hzL' : (3 : ℝ) ^ (-k) * normalizedL2On (rotCube 1 y k) z.toH1Function.toFun ≤
        8 * C₃ * D k := by
      refine hzL.trans (mul_le_mul_of_nonneg_right ?_ hDk)
      refine (mul_le_mul_of_nonneg_left (hpow k hkI 3) hC₃.le).trans_eq ?_
      ring
    -- the distance of `F - F_l` to the harmonic function
    have hzero : 0 ≤ (C₂ * 2 ^ 6 * 3) := by positivity
    have hEsub : Real.sqrt (volumeAverage (rotCube 1 y k) fun x ↦
          vecDot ((u k hk1 - z.toH1Function).grad x)
            (matVecMul (a x) ((u k hk1 - z.toH1Function).grad x))) ≤
        2 * s * ((C₂ * 2 ^ 6 * 3 + C₃ * 2) * (M + D (k + 2) + D k)) := by
      refine hsub'.trans ((mul_le_mul_of_nonneg_left (add_le_add hEF hEz) zero_le_two).trans ?_)
      have h1 : 0 ≤ C₂ * 2 ^ 6 * 3 * (s * D k) := mul_nonneg hzero (mul_nonneg hs0.le hDk)
      have h2 : 0 ≤ C₃ * 2 * (s * (M + D (k + 2))) :=
        mul_nonneg (by positivity) (mul_nonneg hs0.le (add_nonneg hMk hDk2))
      linarith only [h1, h2]
    have hwL : (3 : ℝ) ^ (-k) * normalizedL2On (rotCube 1 y k)
          (fun x ↦ (u k hk1 - z.toH1Function).toFun x - w.toFun x) ≤
        A * (e k * (M + D (k + 2) + D k)) := by
      rw [← hek'] at hwu
      refine hwu.trans ((mul_le_mul_of_nonneg_left hEsub
        (mul_nonneg (mul_nonneg hC₄.le hek) (inv_nonneg.2 hs0.le))).trans_eq ?_)
      rw [hA]
      field_simp
    -- the triangle inequality
    have hres : MemLp (fun x ↦ (u k hk1 - z.toH1Function).toFun x - w.toFun x) 2
        (volume.restrict (rotCube 1 y k)) := (u k hk1 - z.toH1Function).memL2.sub w.memL2
    have hFv : (fun x ↦ F.toFun x - v x) =ᵐ[volume.restrict (rotCube 1 y k)]
        fun x ↦ ((u k hk1 - z.toH1Function).toFun x - w.toFun x) + z.toH1Function.toFun x := by
      filter_upwards [hvw] with x hx
      rw [hx, H1Function.sub_toFun]
      change F.toFun x - w.toFun x =
        F.toFun x - z.toH1Function.toFun x - w.toFun x + z.toH1Function.toFun x
      ring
    have hmem : MemLp (fun x ↦ F.toFun x - v x) 2 (volume.restrict (rotCube 1 y k)) :=
      (hres.add z.toH1Function.memL2).ae_eq hFv.symm
    have hnorm : normalizedL2On (rotCube 1 y k) (fun x ↦ F.toFun x - v x) =
        normalizedL2On (rotCube 1 y k) (fun x ↦
          ((u k hk1 - z.toH1Function).toFun x - w.toFun x) + z.toH1Function.toFun x) := by
      unfold normalizedL2On volumeAverage
      exact congrArg Real.sqrt (congrArg _ (integral_congr_ae
        (hFv.mono fun x hx ↦ congrArg (· ^ 2) hx)))
    have htri := Algsuperdiff.Section4.Support.normalizedL2On_add_le hres z.toH1Function.memL2
    rw [← hnorm] at htri
    have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (-k) := zpow_nonneg three_pos.le _
    have htot := (mul_le_mul_of_nonneg_left htri h3).trans_eq (mul_add _ _ _)
    refine ⟨v, ?_, ?_, ?_⟩
    · rwa [← hone k]
    · rwa [← hone k]
    rw [← hone k]
    refine htot.trans ((add_le_add hwL hzL').trans ?_)
    -- all errors are at most one
    have h4 : e k * (M + D (k + 2) + D k) ≤ e k * M + D (k + 2) + D k := by
      nlinarith only [mul_le_mul_of_nonneg_right hek1 (add_nonneg hDk2 hDk)]
    have h5 := mul_le_mul_of_nonneg_left h4 hA0.le
    have h6 : 0 ≤ e k * M := mul_nonneg hek hMk
    rw [hK]
    nlinarith only [h5, mul_nonneg hC₃.le h6, mul_nonneg hC₃.le hDk, mul_nonneg hC₃.le hDk2,
      mul_nonneg hA0.le h6, mul_nonneg hA0.le hDk, mul_nonneg hA0.le hDk2, h6, hDk, hDk2]
  choose! v hv using hstep
  have hFmem : MemLp F.toFun 2 (volume.restrict (cube y l₁)) := F.memL2
  have hchain := H₅ y l₀ l₁ hlt F.toFun hFmem v (fun k hk ↦ (hv k hk).1) (fun k hk ↦ (hv k hk).2.1)
  -- absorb the largest oscillation
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.Icc l₀ l₁)
    (fun k ↦ cubeOscillation (cube y k) k F.toFun) ⟨l₀, Finset.left_mem_Icc.2 hlt.le⟩
  set S := cubeOscillation (cube y j) j F.toFun with hS
  have hS0 : 0 ≤ S := hM0 j
  set T := ∑ k ∈ Finset.Icc l₀ l₁, D k with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg hD0
  set M₁ := cubeOscillation (cube y l₁) l₁ F.toFun with hM₁
  have hM₁0 : 0 ≤ M₁ := hM0 l₁
  have hsum : ∑ k ∈ Finset.Ioc l₀ (l₁ - 2),
        (3 : ℝ) ^ (-k) * normalizedL2On (cube y k) (fun x ↦ F.toFun x - v k x) ≤
      K * (ca * S + 2 * T) := by
    have hI : Finset.Ioc l₀ (l₁ - 2) ⊆ Finset.Icc l₀ l₁ := fun k hk ↦ by
      rw [Finset.mem_Ioc] at hk
      exact Finset.mem_Icc.2 ⟨hk.1.le, by omega⟩
    have h1 : ∑ k ∈ Finset.Ioc l₀ (l₁ - 2), e k ≤ ca :=
      (Finset.sum_le_sum_of_subset_of_nonneg hI fun k _ _ ↦ he0 k).trans hsmall
    have h2 : ∑ k ∈ Finset.Ioc l₀ (l₁ - 2), D k ≤ T :=
      Finset.sum_le_sum_of_subset_of_nonneg hI fun k hk _ ↦ hD0 k hk
    have h3 : ∑ k ∈ Finset.Ioc l₀ (l₁ - 2), D (k + 2) ≤ T := by
      have h := Finset.sum_map (Finset.Ioc l₀ (l₁ - 2)) (addRightEmbedding (2 : ℤ)) D
      simp only [addRightEmbedding_apply] at h
      rw [← h, Finset.map_add_right_Ioc]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k hk _ ↦ hD0 k hk
      rw [Finset.mem_Ioc] at hk
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have h4 : ∀ k ∈ Finset.Ioc l₀ (l₁ - 2),
        (3 : ℝ) ^ (-k) * normalizedL2On (cube y k) (fun x ↦ F.toFun x - v k x) ≤
          K * (e k * S + D k + D (k + 2)) := fun k hk ↦ by
      refine (hv k hk).2.2.trans (mul_le_mul_of_nonneg_left ?_ hK0.le)
      have hk' := Finset.mem_Ioc.1 hk
      have h := hmax (k + 2) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      gcongr
      exact he0 k
    refine (Finset.sum_le_sum h4).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ?_ hK0.le
    have h5 := mul_le_mul_of_nonneg_right h1 hS0
    linarith only [h2, h3, h5]
  have hSle : S ≤ C₅ * (M₁ + K * (ca * S + 2 * T)) :=
    (hchain j hj).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum) hC₅.le)
  have habsorb : C₅ * K * ca ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_pos hC₅ hK0).le).trans_eq ?_
    field_simp
  have hSfin : S ≤ 2 * C₅ * M₁ + 4 * C₅ * K * T := by
    have h := mul_le_mul_of_nonneg_right habsorb hS0
    linarith only [hSle, h]
  refine (hmax l₀ (Finset.left_mem_Icc.2 hlt.le)).trans (hSfin.trans ?_)
  have hK1 : 1 ≤ K := by
    rw [hK]
    linarith only [hC₃, hA0]
  have h1 : 2 * C₅ ≤ C := by
    rw [hC]
    nlinarith only [hC₁, hC₂, mul_le_mul_of_nonneg_left hK1 hC₅.le, hC₅]
  have h2 : 4 * C₅ * K ≤ C := by
    rw [hC]
    linarith only [hC₁, hC₂]
  rw [mul_add C]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 hM₁0) (mul_le_mul_of_nonneg_right h2 hT0)

end AnomalousScaling.LocalStability
