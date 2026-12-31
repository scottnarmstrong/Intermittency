module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.LocalStability.Defs.Quantities
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.TwoLevel.Defs.Error
public import Algsuperdiff.Section3.Cutoff.Limit
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.LocalStability.Est.Field
import AnomalousScaling.LocalStability.Pair.Dual
import AnomalousScaling.LocalStability.Pair.Steps
import AnomalousScaling.LocalStability.Whitney.Geometry
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.TwoLevel.Defs.ShellBand
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8
import Algsuperdiff.Section5.Support.VecGauge

/-!
# The pairing on a Whitney cube: Lemma `l.loc.pair`

AZ `sections/12-local-stability.tex:156-190`. For a Whitney cube `Q` of scale `l`, a Hölder
field `G` vanishing outside `3Q` and a solution `F` of `-∇·a_L∇F = ∇·g₀` in `81Q`,

`|∫ G · Δa ∇F| ≤ C |Q| σ_Q ⟨G⟩_{9Q} (1 + ē_Q + E_Q)^{M₀}
    ((ē_Q + E_Q) M(81Q;F) + δ_{l+4}(81Q;g₀))`,

where `⟨G⟩_U = ‖G‖_{L^∞(U)} + 3^{t/2}[G]_{C^{0,1/2}(U)}` enters through bounds `A` on `|G|` and
`K` on its Hölder quotients. Step 3, the smooth part `Ψ_Q` of `Δa`, is here.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Section5.Support (vecNorm_le_sqrt_dim_mul_norm)
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (norm_le_vecNorm)
open AnomalousScaling.LocalStability.Whitney
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- `|Bᵗ v| ≤ d² ‖B‖ |v|` with the entrywise supremum norm of `B`. -/
private theorem locPair_vecNorm_transpose_le (B : Mat d) (v : Vec d) :
    vecNorm (matVecMul (matTranspose B) v) ≤ (d : ℝ) ^ 2 * ‖B‖ * vecNorm v := by
  have h1 : ‖matVecMul (matTranspose B) v‖ ≤ d * (‖B‖ * vecNorm v) := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (norm_nonneg _) (vecNorm_nonneg _)))).2 fun i ↦ ?_
    change ‖∑ j, B j i * v j‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm B)
      ((norm_le_pi_norm v j).trans (norm_le_vecNorm v)) (norm_nonneg _) (norm_nonneg _)
  have hsd : Real.sqrt d ≤ d := by
    refine (Real.sqrt_le_left (Nat.cast_nonneg _)).2 ?_
    exact_mod_cast Nat.le_self_pow two_ne_zero d
  refine (vecNorm_le_sqrt_dim_mul_norm _).trans
    ((mul_le_mul hsd h1 (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_)
  ring

/-- **Step 3** (`12:189`), the bound `⟨Ψᵗ G⟩_U ≤ C P ⟨G⟩_U`: for `‖Ψ‖ ≤ P` with Lipschitz
constant `P 3^{-l}` on `U = c + □_{l+2}`. -/
private theorem locPair_transpose_mul {c : Vec d} {l : ℤ} {Ψ : CoeffField d} {P A K : ℝ}
    (hP : 0 ≤ P) (hΨ : ∀ y ∈ cube c (l + 2), ‖Ψ y‖ ≤ P)
    (hlip : LipschitzOnWith (P * (3 : ℝ) ^ (-l)).toNNReal Ψ (cube c (l + 2)))
    {G : Vec d → Vec d} (hGA : ∀ y ∈ cube c (l + 2), vecNorm (G y) ≤ A)
    (hGK : ∀ y ∈ cube c (l + 2), ∀ z ∈ cube c (l + 2),
      vecNorm (G y - G z) ≤ K * vecNorm (y - z) ^ (1 / 2 : ℝ)) :
    (∀ y ∈ cube c (l + 2),
        vecNorm (matVecMul (matTranspose (Ψ y)) (G y)) ≤ (d : ℝ) ^ 2 * P * A) ∧
      ∀ y ∈ cube c (l + 2), ∀ z ∈ cube c (l + 2),
        vecNorm (matVecMul (matTranspose (Ψ y)) (G y) - matVecMul (matTranspose (Ψ z)) (G z)) ≤
          (d : ℝ) ^ 2 * P * (K + (3 : ℝ) ^ (-l) * (3 : ℝ) ^ (((l + 2 : ℤ) : ℝ) / 2) * A) *
            vecNorm (y - z) ^ (1 / 2 : ℝ) := by
  refine ⟨fun y hy ↦ (locPair_vecNorm_transpose_le _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hΨ y hy) (sq_nonneg _)) (hGA y hy) (vecNorm_nonneg _)
    (mul_nonneg (sq_nonneg _) hP)), fun y hy z hz ↦ ?_⟩
  set r := vecNorm (y - z) ^ (1 / 2 : ℝ) with hr
  set q := (3 : ℝ) ^ (((l + 2 : ℤ) : ℝ) / 2) with hq
  have hr0 : 0 ≤ r := Real.rpow_nonneg (vecNorm_nonneg _) _
  -- the distance in the supremum metric is at most `3^{(l+2)/2} |y - z|^{1/2}`
  have hdist : dist y z ≤ q * r := by
    have hball : dist y z ≤ (3 : ℝ) ^ (l + 2) := by
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (zpow_nonneg zero_le_three _)).2 fun i ↦ ?_
      rw [cube] at hy hz
      obtain ⟨y0, hy0, rfl⟩ := hy
      obtain ⟨z0, hz0, rfl⟩ := hz
      rw [mem_openCubeSet_originCube_iff] at hy0 hz0
      simp only [vadd_eq_add, Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hy0 i).1, (hz0 i).2], by linarith [(hy0 i).2, (hz0 i).1]⟩
    have hq2 : Real.sqrt ((3 : ℝ) ^ (l + 2)) = q := by
      rw [hq, Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul zero_le_three]
      congr 1
      ring
    have hr2 : Real.sqrt (vecNorm (y - z)) = r := Real.sqrt_eq_rpow _
    have hle : dist y z ≤ vecNorm (y - z) :=
      (dist_eq_norm y z).trans_le (norm_le_vecNorm _)
    calc dist y z = Real.sqrt (dist y z) * Real.sqrt (dist y z) :=
          (Real.mul_self_sqrt dist_nonneg).symm
      _ ≤ q * r := by
          rw [← hq2, ← hr2]
          exact mul_le_mul (Real.sqrt_le_sqrt hball) (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
  have hΨd : ‖Ψ y - Ψ z‖ ≤ P * (3 : ℝ) ^ (-l) * (q * r) := by
    have h := hlip.dist_le_mul y hy z hz
    rw [Real.coe_toNNReal _ (mul_nonneg hP (zpow_nonneg zero_le_three _)), dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdist (mul_nonneg hP (zpow_nonneg zero_le_three _)))
  have hsplit : matVecMul (matTranspose (Ψ y)) (G y) - matVecMul (matTranspose (Ψ z)) (G z) =
      matVecMul (matTranspose (Ψ y)) (G y - G z) +
        matVecMul (matTranspose (Ψ y - Ψ z)) (G z) := by
    change (Ψ y).transpose.mulVec (G y) - (Ψ z).transpose.mulVec (G z) =
      (Ψ y).transpose.mulVec (G y - G z) + (Ψ y - Ψ z).transpose.mulVec (G z)
    rw [Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.mulVec_sub]
    abel
  have htri : ∀ v w : Vec d, vecNorm (v + w) ≤ vecNorm v + vecNorm w := fun v w ↦ by
    unfold Homogenization.Book.Ch02.vecNorm
    rw [WithLp.toLp_add]
    exact norm_add_le _ _
  rw [hsplit]
  refine (htri _ _).trans ?_
  have h1 := (locPair_vecNorm_transpose_le (Ψ y) (G y - G z)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hΨ y hy) (sq_nonneg (d : ℝ))) (hGK y hy z hz)
      (vecNorm_nonneg _) (mul_nonneg (sq_nonneg _) hP))
  have h2 := (locPair_vecNorm_transpose_le (Ψ y - Ψ z) (G z)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hΨd (sq_nonneg (d : ℝ))) (hGA z hz)
      (vecNorm_nonneg _) (by positivity))
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← hr]
  ring

/-- **Lemma `l.loc.pair`** on a cube `Q = c + □_l`, deterministically: `a` has symmetric part
`ν I` on `81Q`, `H` and `H'` are constant skew matrices, `e` bounds the errors on `9Q` and `81Q`,
and `Ψ` is the smooth part, with `‖Ψ‖ ≤ σ E` and Lipschitz constant `σ E 3^{-l}` on `9Q`. -/
private theorem locPair_cube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Vec d) (l : ℤ) (a : CoeffField d) (ν : ℝ),
      IsUniformlyElliptic (rotCube 1 c (l + 4)) a →
      (∀ y ζ, vecDot ζ (matVecMul (a y) ζ) = ν * vecNormSq ζ) →
      ∀ H H' : Mat d, matTranspose H = -H → matTranspose H' = -H' →
      ∀ σ σ' e E : ℝ, 0 < σ → σ / 2 ≤ σ' → σ' ≤ 3 * σ → 0 ≤ E →
      homogErrorS (1 / 16) 1 c (l + 2) (fun y ↦ a y - H) σ ≤ e →
      homogErrorS (1 / 16) 1 c (l + 4) (fun y ↦ a y - H') σ' ≤ e →
      ∀ Ψ : CoeffField d, (∀ y ∈ cube c (l + 2), ‖Ψ y‖ ≤ σ * E) →
      LipschitzOnWith (σ * E * (3 : ℝ) ^ (-l)).toNNReal Ψ (cube c (l + 2)) →
      ∀ (g : Vec d → Vec d) (D : ℝ), MemVectorL2 (rotCube 1 c (l + 4)) g → 0 ≤ D →
      holderHalfSeminorm (rotCube 1 c (l + 4)) g ≤
        ENNReal.ofReal (σ * D * (3 : ℝ) ^ (-(((l : ℝ) + 4) / 2))) →
      ∀ F : H1Function (rotCube 1 c (l + 4)),
      IsDivFormWeakSolutionOn a (rotCube 1 c (l + 4)) F g →
      ∀ (G : Vec d → Vec d) (A K : ℝ), 0 ≤ A → 0 ≤ K →
      (∀ y ∈ cube c (l + 2), vecNorm (G y) ≤ A) →
      (∀ y ∈ cube c (l + 2), ∀ z ∈ cube c (l + 2),
        vecNorm (G y - G z) ≤ K * vecNorm (y - z) ^ (1 / 2 : ℝ)) →
      MemVectorL2 (rotCube 1 c (l + 2)) G →
      MemVectorL2 (rotCube 1 c (l + 2))
        (fun y ↦ matVecMul (matTranspose (Ψ y)) (G y)) →
      |volumeAverage (rotCube 1 c (l + 2)) fun y ↦
          vecDot (G y) (matVecMul (a y - H - σ • (1 : Mat d) + Ψ y) (F.grad y))| ≤
        C * (A + (3 : ℝ) ^ (((l + 2 : ℤ) : ℝ) / 2) * K) * σ * (1 + e + E) ^ 9 *
          ((e + E) * cubeOscillation (rotCube 1 c (l + 4)) (l + 4) F.toFun + D) := by
  obtain ⟨C₁, hC₁, hflux⟩ := exists_pairing_flux_defect_le d
  obtain ⟨C₂, hC₂, hdual⟩ := exists_abs_average_dot_le_holder d
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  refine ⟨C₁ + C₂ * (10 * (d : ℝ) ^ 2) * C₁, by positivity,
    fun c l a ν ha hsym H H' hH hH' σ σ' e E hσ hσ1 hσ2 hE he he' Ψ hΨ hlip g D hg hD hgH F hF
      G A K hA hK hGA hGK hGmem hΨGmem ↦ ?_⟩
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have he0 : 0 ≤ e := (homogErrorS_nonneg (by norm_num) ..).trans he
  have hUQ : rotCube (1 : Mat d) c (l + 2) ⊆ rotCube 1 c (l + 4) := by
    rw [compare_rotCube_one, compare_rotCube_one]
    refine Set.vadd_set_mono fun y hy ↦ ?_
    rw [mem_openCubeSet_originCube_iff] at hy ⊢
    have h3 : (3 : ℝ) ^ (l + 2) ≤ (3 : ℝ) ^ (l + 4) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact fun i ↦ ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  have : IsFiniteMeasure (volume.restrict (rotCube (1 : Mat d) c (l + 2))) :=
    isFiniteMeasure_restrict.2 (rotCube_isDomain h1 c (l + 2)).2.1.measure_lt_top.ne
  obtain ⟨hgrad, hpair⟩ :=
    hflux c l a ν ha hsym H H' hH hH' σ σ' e hσ hσ1 hσ2 he he' g D hg hD hgH F hF
  set M := cubeOscillation (rotCube 1 c (l + 4)) (l + 4) F.toFun with hM
  have hM0 : 0 ≤ M := mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  set q := (3 : ℝ) ^ (((l + 2 : ℤ) : ℝ) / 2) with hq
  set W := A + q * K with hW
  have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_three _
  have hW0 : 0 ≤ W := add_nonneg hA (mul_nonneg hq0 hK)
  have hFL : MemVectorL2 (rotCube 1 c (l + 2)) F.grad :=
    F.grad_memVectorL2.mono_measure (Measure.restrict_mono hUQ le_rfl)
  -- the homogenization error
  have hfirst := hpair G A K hA hK hGA hGK hGmem
  -- the smooth part
  obtain ⟨hΨA, hΨK⟩ := locPair_transpose_mul (mul_nonneg hσ.le hE) hΨ hlip hGA hGK
  have hsecond : |volumeAverage (rotCube 1 c (l + 2)) fun y ↦
        vecDot (matVecMul (matTranspose (Ψ y)) (G y)) (F.grad y)| ≤
      C₂ * (10 * (d : ℝ) ^ 2 * (σ * E) * W) * (C₁ * (1 + e) ^ 8 * (M + D)) := by
    set K' := (d : ℝ) ^ 2 * (σ * E) * (K + (3 : ℝ) ^ (-l) * q * A) with hK'
    have hK'0 : 0 ≤ K' := by
      have := zpow_nonneg (zero_le_three (α := ℝ)) (-l)
      positivity
    have hA' : 0 ≤ (d : ℝ) ^ 2 * (σ * E) * A := by positivity
    have hB : 0 ≤ C₁ * (1 + e) ^ 8 * (M + D) := by
      have := add_nonneg hM0 hD
      positivity
    have h := hdual c (l + 2) (fun y ↦ matVecMul (matTranspose (Ψ y)) (G y)) F.grad
      ((d : ℝ) ^ 2 * (σ * E) * A) K' _ hA' hK'0 hB hΨA hΨK
      (by rwa [compare_rotCube_one] at hFL) hgrad
    rw [← compare_rotCube_one, ← hq] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₂.le) hB)
    have h9 : (3 : ℝ) ^ (-l) * q * q = 9 := by
      have h2 : q * q = (3 : ℝ) ^ (l + 2) := by
        rw [hq, ← Real.rpow_add three_pos, ← Real.rpow_intCast]
        congr 1
        ring
      rw [mul_assoc, h2, ← zpow_add₀ (three_ne_zero' ℝ),
        show -l + (l + 2) = 2 by ring]
      norm_num
    have hsum : (d : ℝ) ^ 2 * (σ * E) * A + q * K' =
        (d : ℝ) ^ 2 * (σ * E) * (10 * A + q * K) := by
      rw [hK']
      linear_combination ((d : ℝ) ^ 2 * (σ * E) * A) * h9
    rw [hsum]
    have h10 : 10 * A + q * K ≤ 10 * W := by
      have := mul_nonneg hq0 hK
      rw [hW]
      linarith
    refine (mul_le_mul_of_nonneg_left h10 (by positivity)).trans_eq ?_
    ring
  have hsplit : (volumeAverage (rotCube 1 c (l + 2)) fun y ↦
        vecDot (G y) (matVecMul (a y - H - σ • (1 : Mat d) + Ψ y) (F.grad y))) =
      (volumeAverage (rotCube 1 c (l + 2)) fun y ↦
          vecDot (G y) (matVecMul (a y - H) (F.grad y) - σ • F.grad y)) +
        volumeAverage (rotCube 1 c (l + 2)) fun y ↦
          vecDot (matVecMul (matTranspose (Ψ y)) (G y)) (F.grad y) := by
    have haU : IsUniformlyElliptic (rotCube 1 c (l + 2)) a :=
      compare_isUniformlyElliptic_mono ha hUQ
    have hf1 : MemVectorL2 (rotCube 1 c (l + 2))
        fun y ↦ matVecMul (a y - H) (F.grad y) - σ • F.grad y := by
      have h : MemVectorL2 (rotCube 1 c (l + 2)) fun y ↦
          matVecMul (a y) (F.grad y) - matVecMul H (F.grad y) - σ • F.grad y := by
        refine ((compare_memVectorL2_flux haU hFL).sub ?_).sub (hFL.const_smul σ)
        exact MemLp.of_eval fun i ↦ memLp_finsetSum _ fun j _ ↦
          (MemLp.eval hFL j).const_mul (H i j)
      refine h.congr_norm ?_ (.of_forall fun y ↦ by rw [sub_matVecMul])
      refine h.aestronglyMeasurable.congr (.of_forall fun y ↦ ?_)
      change _ = matVecMul (a y - H) (F.grad y) - σ • F.grad y
      rw [sub_matVecMul]
    have i1 : IntegrableOn (fun y ↦
        vecDot (G y) (matVecMul (a y - H) (F.grad y) - σ • F.grad y))
        (rotCube 1 c (l + 2)) :=
      integrable_finsetSum _ fun i _ ↦ (hGmem.eval i).integrable_mul (hf1.eval i)
    have i2 : IntegrableOn (fun y ↦ vecDot (matVecMul (matTranspose (Ψ y)) (G y)) (F.grad y))
        (rotCube 1 c (l + 2)) :=
      integrable_finsetSum _ fun i _ ↦ (hΨGmem.eval i).integrable_mul (hFL.eval i)
    have hpt : ∀ y, vecDot (G y) (matVecMul (a y - H - σ • (1 : Mat d) + Ψ y) (F.grad y)) =
        vecDot (G y) (matVecMul (a y - H) (F.grad y) - σ • F.grad y) +
          vecDot (matVecMul (matTranspose (Ψ y)) (G y)) (F.grad y) := fun y ↦ by
      have hm : matVecMul (a y - H - σ • (1 : Mat d) + Ψ y) (F.grad y) =
          matVecMul (a y - H) (F.grad y) - σ • F.grad y + matVecMul (Ψ y) (F.grad y) := by
        change (a y - H - σ • (1 : Mat d) + Ψ y).mulVec (F.grad y) =
          (a y - H).mulVec (F.grad y) - σ • F.grad y + (Ψ y).mulVec (F.grad y)
        rw [Matrix.add_mulVec, Matrix.sub_mulVec (a y - H), Matrix.smul_mulVec,
          Matrix.one_mulVec]
      have ht : vecDot (G y) (matVecMul (Ψ y) (F.grad y)) =
          vecDot (matVecMul (matTranspose (Ψ y)) (G y)) (F.grad y) := by
        change dotProduct (G y) ((Ψ y).mulVec (F.grad y)) =
          dotProduct ((Ψ y).transpose.mulVec (G y)) (F.grad y)
        rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      rw [hm, ← ht]
      change dotProduct (G y) (_ + _) = dotProduct (G y) _ + dotProduct (G y) _
      rw [dotProduct_add]
    unfold volumeAverage
    simp only [hpt]
    rw [integral_add i1 i2, mul_add]
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add hfirst hsecond).trans ?_)
  rw [← hW]
  set S := 1 + e + E with hS
  set Z := (e + E) * M + D with hZ
  have hS1 : 1 ≤ S := by linarith
  have hZ0 : 0 ≤ Z := add_nonneg (mul_nonneg (add_nonneg he0 hE) hM0) hD
  have heS : (1 + e) ^ 8 ≤ S ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
  have hZ1 : (1 + e) ^ 8 * (e * M + D) ≤ S ^ 9 * Z := by
    refine mul_le_mul (heS.trans (pow_le_pow_right₀ hS1 (by norm_num))) ?_
      (add_nonneg (mul_nonneg he0 hM0) hD) (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hE) hM0) le_rfl
  have hZ2 : (1 + e) ^ 8 * (E * (M + D)) ≤ S ^ 9 * Z := by
    have h : E * (M + D) ≤ S * Z := by
      have h1 : E * M ≤ Z := by
        refine le_trans ?_ (le_add_of_nonneg_right hD)
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left he0) hM0
      have h2 : E * D ≤ (e + E) * Z :=
        mul_le_mul (le_add_of_nonneg_left he0)
          (le_add_of_nonneg_left (mul_nonneg (add_nonneg he0 hE) hM0)) hD (add_nonneg he0 hE)
      have h3 : S * Z = Z + (e + E) * Z := by
        rw [hS]
        ring
      rw [h3, mul_add]
      exact add_le_add h1 h2
    refine (mul_le_mul heS h (mul_nonneg hE (add_nonneg hM0 hD)) (by positivity)).trans_eq ?_
    ring
  calc _ = C₁ * W * σ * ((1 + e) ^ 8 * (e * M + D)) +
          C₂ * (10 * (d : ℝ) ^ 2) * C₁ * W * σ * ((1 + e) ^ 8 * (E * (M + D))) := by ring
    _ ≤ C₁ * W * σ * (S ^ 9 * Z) + C₂ * (10 * (d : ℝ) ^ 2) * C₁ * W * σ * (S ^ 9 * Z) :=
      add_le_add (mul_le_mul_of_nonneg_left hZ1 (by positivity))
        (mul_le_mul_of_nonneg_left hZ2 (by positivity))
    _ = _ := by ring

/-- **AZ Lemma `l.loc.pair`** (`12:156-161`). `A` bounds `|G|` and `K` the Hölder-`1/2`
quotients of `G` on `U = 9Q`, so `A + 3^{(l+2)/2} K` is `⟨G⟩_U`. The statement holds for every
`L > L'`, `m ≥ L` and every shell sequence outside the exceptional set. -/
theorem exists_whitney_pairing_le (d : ℕ) [NeZero d] {cstar : ℝ} (hc : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∃ M₀ : ℕ,
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (W' : Set (Vec d)) (L' L m : ℤ), L' < L → L ≤ m → ∀ Q ∈ whitneyCubes W' L',
      ∀ ω : ℤ → ShellField d, Cutoff.LowerTailGood ω →
      ∀ (G : Vec d → Vec d) (A K : ℝ), 0 ≤ A → 0 ≤ K →
        (∀ y ∈ cube (cubeCenter Q) (Q.scale + 2), vecNorm (G y) ≤ A) →
        (∀ y ∈ cube (cubeCenter Q) (Q.scale + 2), ∀ z ∈ cube (cubeCenter Q) (Q.scale + 2),
          vecNorm (G y - G z) ≤ K * vecNorm (y - z) ^ (1 / 2 : ℝ)) →
        (∀ y ∉ dilatedCube 3 Q, G y = 0) →
      ∀ (F : H1Function (cube (cubeCenter Q) (Q.scale + 4))) (g : Vec d → Vec d),
        holderHalfSeminorm (cube (cubeCenter Q) (Q.scale + 4)) g ≠ ∞ →
        IsDivFormWeakSolutionOn (coeffField M.nu L ω) (cube (cubeCenter Q) (Q.scale + 4)) F g →
      let ebar := patchBarError
        (fun x i ↦ TwoLevel.cubeError M (1 / 16) x i L ω) Q
      let E := patchSmoothSize γ (fun k ↦
        (Root.shellSize γ k (cube (cubeCenter Q) (Q.scale + 3)) (ω k)).toReal) Q.scale m
      |∫ y, vecDot (G y)
          (matVecMul (patchDefect M.nu (sigmaBar M) W' L' L ω y) (F.grad y))| ≤
        C * cubeVolume Q * sigmaBar M (Q.scale + 2) *
          (A + (3 : ℝ) ^ (((Q.scale + 2 : ℤ) : ℝ) / 2) * K) * patchFactor M₀ ebar E *
          ((ebar + E) *
              cubeOscillation (cube (cubeCenter Q) (Q.scale + 4)) (Q.scale + 4) F.toFun +
            (sizeDelta (sigmaBar M) (Q.scale + 4)
              (cube (cubeCenter Q) (Q.scale + 4)) g).toReal) := by
  obtain ⟨C₁, hC₁, hcube⟩ := locPair_cube d
  obtain ⟨CΨ, γΨ, hCΨ, hγΨ, hΨ⟩ := exists_patchPsi_bounds d hc
  obtain ⟨Cd, -, hratio⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γr, hγr, hratio⟩ := hratio cstar hc
  set Θ : ℝ := max 1 CΨ with hΘ
  have hΘ1 : 1 ≤ Θ := le_max_left _ _
  have hCΨΘ : CΨ ≤ Θ := le_max_right _ _
  refine ⟨9 ^ d * C₁ * Θ ^ 10 * 3, min (min γΨ γr) (1 / 8), by positivity,
    lt_min (lt_min hγΨ hγr.1) (by norm_num), 9, ?_⟩
  intro γ M hM hγ W' L' L m hL hLm Q hQ ω hω G A K hA hK hGA hGK hG0
  have hγΨ' : γ ≤ γΨ := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγr' : γ ≤ γr := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ8 : γ ≤ 1 / 8 := hγ.trans (min_le_right _ _)
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hΨQ := hΨ γ M hM hγΨ' W' L' L m hL Q hQ L le_rfl hLm ω hω
  have hr := fun a b (hab : a ≤ b) ↦ (hratio γ M hM).2 hγr' a b hab
  obtain ⟨hγM, -, -⟩ := hM
  have hγ0 : 0 < γ := hγM ▸ M.shellPrefix.gamma_pos
  set l := Q.scale with hl
  set c := cubeCenter Q with hcQ
  intro F g hgfin hF ebar E
  have hlL' : l ≤ L' - 1 := whitney_scale_le hQ
  have hlL : l + 2 ≤ L := by omega
  have hσpos : ∀ k, 0 < sigmaBar M k := fun k ↦ (Annealed.sigmaBar M k).2
  set σ := sigmaBar M (l + 2) with hσ
  have hσ0 : 0 < σ := hσpos _
  -- the comparison of the diffusivities, `(e.pre.ratio)`
  have hcomp : ∀ k, l + 2 ≤ k → k ≤ l + 4 →
      σ / 2 ≤ sigmaBar M k ∧ sigmaBar M k ≤ 3 * σ := by
    intro k hk hk4
    obtain ⟨h2, h3, -⟩ := hr (l + 2) k hk
    change 1 / 2 * σ ≤ sigmaBar M k at h2
    change sigmaBar M k ≤ 2 * (3 : ℝ) ^ (γ * ((k : ℝ) - ((l + 2 : ℤ) : ℝ))) * σ at h3
    refine ⟨by linarith, h3.trans (mul_le_mul_of_nonneg_right ?_ hσ0.le)⟩
    have hk2 : (k : ℝ) - ((l + 2 : ℤ) : ℝ) ≤ 2 := by
      have : (k : ℝ) ≤ (l : ℝ) + 4 := by exact_mod_cast hk4
      push_cast
      linarith
    have hk0 : 0 ≤ (k : ℝ) - ((l + 2 : ℤ) : ℝ) := sub_nonneg.2 (by exact_mod_cast hk)
    have h4 : (3 : ℝ) ^ (γ * ((k : ℝ) - ((l + 2 : ℤ) : ℝ))) ≤ (3 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((mul_le_mul hγ8 hk2 hk0 (by norm_num)).trans_eq (by norm_num))
    have h5 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 / 2 := by
      refine (pow_le_pow_iff_left₀ (Real.rpow_nonneg zero_le_three _) (by norm_num)
        four_ne_zero).1 ?_
      rw [← Real.rpow_mul_natCast zero_le_three]
      norm_num
    linarith
  -- the matrices and the errors
  set H := cubeSkew M.nu L Q ω with hH
  set H' : Mat d := if l + 4 ≤ L then
    volumeAverageMat (cube c (l + 4)) (TwoLevel.shellBand ω (l + 4) L) else 0 with hH'
  have hband : ∀ (k : ℤ) (y : Vec d), TwoLevel.shellBand ω k L y =
      coeffField M.nu L ω y - coeffField M.nu k ω y := fun k y ↦ by
    rw [TwoLevel.coeffField_eq_add_shellBand M.nu ω k L y, add_sub_cancel_left]
  have hHband : H = volumeAverageMat (cube c (l + 2)) (TwoLevel.shellBand ω (l + 2) L) := by
    rw [hH, cubeSkew, ← hl, ← hcQ]
    exact congrArg _ (funext fun y ↦ (hband _ y).symm)
  have havgskew : ∀ (U : Set (Vec d)) (k : ℤ),
      matTranspose (volumeAverageMat U (TwoLevel.shellBand ω k L)) =
        -volumeAverageMat U (TwoLevel.shellBand ω k L) := by
    intro U k
    funext i j
    have h : ∀ y, TwoLevel.shellBand ω k L y j i = -TwoLevel.shellBand ω k L y i j := fun y ↦
      congrFun (congrFun (TwoLevel.matTranspose_shellBand ω k L y) i) j
    change volumeAverage U (fun y ↦ TwoLevel.shellBand ω k L y j i) =
      -volumeAverage U (fun y ↦ TwoLevel.shellBand ω k L y i j)
    simp only [volumeAverage, h, integral_neg, mul_neg]
  have hHskew : matTranspose H = -H := hHband ▸ havgskew _ _
  have hH'skew : matTranspose H' = -H' := by
    rw [hH']
    split_ifs
    · exact havgskew _ _
    · change (0 : Mat d).transpose = -0
      rw [Matrix.transpose_zero, neg_zero]
  set e9 := TwoLevel.cubeError M (1 / 16) c (l + 2) L ω with he9
  set e81 := TwoLevel.cubeError M (1 / 16) c (l + 4) L ω with he81
  have hebar : ebar = e9 + e81 := rfl
  have he90 : 0 ≤ e9 := homogErrorS_nonneg (by norm_num) ..
  have he810 : 0 ≤ e81 := homogErrorS_nonneg (by norm_num) ..
  have herr9 : homogErrorS (1 / 16) 1 c (l + 2) (fun y ↦ coeffField M.nu L ω y - H) σ ≤ ebar := by
    refine le_trans (le_of_eq ?_) (hebar ▸ le_add_of_nonneg_right he810 : e9 ≤ ebar)
    rw [he9, TwoLevel.cubeError, ite_eq_left hlL, min_eq_left hlL, ← hHband]
  have herr81 : homogErrorS (1 / 16) 1 c (l + 4) (fun y ↦ coeffField M.nu L ω y - H')
      (sigmaBar M (min (l + 4) L)) ≤ ebar :=
    hebar ▸ le_add_of_nonneg_left he90
  obtain ⟨hσ1, hσ2⟩ := hcomp (min (l + 4) L) (le_min (by omega) hlL) (min_le_left _ _)
  have hebar0 : 0 ≤ ebar := hebar ▸ add_nonneg he90 he810
  -- the smooth part
  have hEnn : 0 ≤ E := by
    refine add_nonneg (mul_nonneg hγ0.le (sq_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _)
        ENNReal.toReal_nonneg))
  set Ψ := patchPsi M.nu (sigmaBar M) W' L' L L Q ω with hΨdef
  obtain ⟨hΨb, hΨlip⟩ := hΨQ
  have hΨb' : ∀ y ∈ cube c (l + 2), ‖Ψ y‖ ≤ σ * (CΨ * E) := fun y hy ↦
    (hΨb y hy).trans_eq (by rw [hσ]; ring)
  have hΨlip' : LipschitzOnWith (σ * (CΨ * E) * (3 : ℝ) ^ (-l)).toNNReal Ψ (cube c (l + 2)) := by
    rw [show σ * (CΨ * E) * (3 : ℝ) ^ (-l) = CΨ * σ * E * (3 : ℝ) ^ (-l) by ring]
    exact hΨlip
  -- the forcing
  set δ := (sizeDelta (sigmaBar M) (l + 4) (cube c (l + 4)) g).toReal with hδ
  have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg
  set D := 3 * δ with hD
  have hσ4 := (hcomp (l + 4) (by omega) le_rfl).2
  have hgH : holderHalfSeminorm (cube c (l + 4)) g ≤
      ENNReal.ofReal (σ * D * (3 : ℝ) ^ (-(((l : ℝ) + 4) / 2))) := by
    set h := (holderHalfSeminorm (cube c (l + 4)) g).toReal with hh
    have hh0 : 0 ≤ h := ENNReal.toReal_nonneg
    have hσ4pos := hσpos (l + 4)
    have hδeq : δ = (sigmaBar M (l + 4))⁻¹ * (3 : ℝ) ^ ((((l + 4 : ℤ)) : ℝ) / 2) * h := by
      rw [hδ, sizeDelta, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    rw [← ENNReal.ofReal_toReal hgfin, ← hh]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (3 : ℝ) ^ ((((l + 4 : ℤ)) : ℝ) / 2) * (3 : ℝ) ^ (-(((l : ℝ) + 4) / 2)) = 1 := by
      rw [← Real.rpow_add three_pos]
      push_cast
      rw [add_neg_cancel, Real.rpow_zero]
    have hheq : h = sigmaBar M (l + 4) * δ * (3 : ℝ) ^ (-(((l : ℝ) + 4) / 2)) := by
      have h4 : sigmaBar M (l + 4) * δ * (3 : ℝ) ^ (-(((l : ℝ) + 4) / 2)) =
          (sigmaBar M (l + 4) * (sigmaBar M (l + 4))⁻¹) * h *
            ((3 : ℝ) ^ ((((l + 4 : ℤ)) : ℝ) / 2) * (3 : ℝ) ^ (-(((l : ℝ) + 4) / 2))) := by
        rw [hδeq]
        ring
      rw [h4, h3, mul_inv_cancel₀ hσ4pos.ne', one_mul, mul_one]
    rw [hheq]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg zero_le_three _)
    refine (mul_le_mul_of_nonneg_right hσ4 hδ0).trans_eq ?_
    rw [hD]
    ring
  -- the cubes
  have hcube2 : cube c (l + 2) = rotCube 1 c (l + 2) := (compare_rotCube_one _ _).symm
  have hcube4 : cube c (l + 4) = rotCube 1 c (l + 4) := (compare_rotCube_one _ _).symm
  have hQbdd : Bornology.IsBounded (cube c (l + 4)) := hcube4 ▸ (rotCube_isDomain h1 c _).2.1
  have haQ : IsUniformlyElliptic (cube c (l + 4)) (coeffField M.nu L ω) :=
    coeffField_isUniformlyElliptic M.nu_pos L ω hQbdd
  have hsym : ∀ y ζ, vecDot ζ (matVecMul (coeffField M.nu L ω y) ζ) = M.nu * vecNormSq ζ := by
    intro y ζ
    have h : symmPart (coeffField M.nu L ω y) = M.nu • (1 : Mat d) := by
      ext i j
      have := coeffField_add_swap M.nu L ω y i j
      simp only [symmPart, Matrix.smul_apply, smul_eq_mul]
      linear_combination (1 / 2 : ℝ) * this
    rw [← vecDot_matVecMul_symmPart, h]
    change dotProduct ζ ((M.nu • (1 : Mat d)).mulVec ζ) = M.nu * dotProduct ζ ζ
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  -- `G`, `Ψᵗ G` and `g` are square integrable
  have hGmem : MemVectorL2 (cube c (l + 2)) G := memVectorL2_cube_of_holderHalf hGK
  have hg : MemVectorL2 (cube c (l + 4)) g := by
    obtain ⟨g', hg', hfin'⟩ : ∃ g' : Vec d → Vec d,
        g' =ᵐ[volume.restrict (cube c (l + 4))] g ∧ holderHalfSup (cube c (l + 4)) g' < ∞ := by
      have h := lt_top_iff_ne_top.2 hgfin
      rw [holderHalfSeminorm] at h
      simpa only [iInf_lt_iff, exists_prop] using h
    refine (memVectorL2_cube_of_holderHalf
      (H := (holderHalfSup (cube c (l + 4)) g').toReal) fun y hy z hz ↦ ?_).ae_eq hg'
    rcases eq_or_ne y z with rfl | hyz
    · simp [Homogenization.Book.Ch02.vecNorm]
    have hpos : 0 < vecNorm (y - z) :=
      (norm_pos_iff.2 (sub_ne_zero.2 hyz)).trans_le (norm_le_vecNorm _)
    have h : ENNReal.ofReal (vecNorm (g' y - g' z) / vecNorm (y - z) ^ (1 / 2 : ℝ)) ≤
        holderHalfSup (cube c (l + 4)) g' :=
      le_iSup₂_of_le y hy (le_iSup₂_of_le z hz le_rfl)
    rw [← ENNReal.ofReal_toReal hfin'.ne,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hpos _)).1 h
  obtain ⟨-, hΨK⟩ := locPair_transpose_mul (mul_nonneg hσ0.le (mul_nonneg hCΨ hEnn))
    hΨb' hΨlip' hGA hGK
  have hΨGmem := memVectorL2_cube_of_holderHalf hΨK
  -- the estimate on `9Q`
  have hmain : |volumeAverage (cube c (l + 2)) fun y ↦ vecDot (G y)
        (matVecMul (coeffField M.nu L ω y - H - σ • (1 : Mat d) + Ψ y) (F.grad y))| ≤
      C₁ * (A + (3 : ℝ) ^ (((l + 2 : ℤ) : ℝ) / 2) * K) * σ * (1 + ebar + CΨ * E) ^ 9 *
        ((ebar + CΨ * E) * cubeOscillation (cube c (l + 4)) (l + 4) F.toFun + D) := by
    revert F hF
    rw [hcube2]
    rw [hcube4] at haQ hg hgH ⊢
    intro F hF
    rw [hcube2] at hGmem hΨGmem
    exact hcube c l (coeffField M.nu L ω) M.nu haQ hsym H H' hHskew hH'skew σ
      (sigmaBar M (min (l + 4) L)) ebar (CΨ * E) hσ0 hσ1 hσ2 (mul_nonneg hCΨ hEnn) herr9 herr81
      Ψ hΨb' hΨlip' g D hg (by positivity) hgH F hF G A K hA hK hGA hGK hGmem hΨGmem
  -- the integral over `ℝ^d` is the integral over `9Q`
  have hdefect : ∀ y, patchDefect M.nu (sigmaBar M) W' L' L ω y =
      coeffField M.nu L ω y - H - σ • (1 : Mat d) + Ψ y := fun y ↦ by
    rw [hΨdef, patchPsi, patchCoeffFine_self, patchDefect, ← hl, ← hσ, ← hH]
    abel
  have hsupp : ∫ y, vecDot (G y)
        (matVecMul (patchDefect M.nu (sigmaBar M) W' L' L ω y) (F.grad y)) =
      ∫ y in cube c (l + 2), vecDot (G y)
        (matVecMul (coeffField M.nu L ω y - H - σ • (1 : Mat d) + Ψ y) (F.grad y)) := by
    simp only [hdefect]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    have h3 : dilatedCube 3 Q ⊆ cube c (l + 2) := by
      have h9 := dilatedCube_zpow_eq_cube Q 2
      rw [← hl, ← hcQ] at h9
      rw [← h9]
      exact Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (by norm_num)
        (cubeRadius_pos Q).le)
    rw [hG0 y fun h ↦ hy (h3 h)]
    simp [vecDot]
  have hvol : (volume (cube c (l + 2))).toReal = 9 ^ d * cubeVolume Q := by
    rw [hcube2, volume_toReal_rotCube h1, cubeVolume_eq_scaleFactor_pow, cubeScaleFactor, ← hl,
      zpow_add₀ (three_ne_zero' ℝ), mul_pow, mul_comm]
    norm_num
  have hvol0 : 0 < (volume (cube c (l + 2))).toReal := by
    rw [hvol]
    exact mul_pos (by positivity) (cubeVolume_pos Q)
  have hint : ∀ f : Vec d → ℝ, ∫ y in cube c (l + 2), f y =
      9 ^ d * cubeVolume Q * volumeAverage (cube c (l + 2)) f := fun f ↦ by
    rw [← hvol, volumeAverage, mul_inv_cancel_left₀ hvol0.ne']
  have hV0 : 0 ≤ 9 ^ d * cubeVolume Q := (hvol ▸ hvol0).le
  rw [hsupp, hint, abs_mul, abs_of_nonneg hV0]
  refine (mul_le_mul_of_nonneg_left hmain hV0).trans ?_
  -- the constants
  set Mosc := cubeOscillation (cube c (l + 4)) (l + 4) F.toFun with hMosc
  have hMosc0 : 0 ≤ Mosc := mul_nonneg (zpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  set W := A + (3 : ℝ) ^ (((l + 2 : ℤ) : ℝ) / 2) * K with hW
  have hW0 : 0 ≤ W := add_nonneg hA (mul_nonneg (Real.rpow_nonneg zero_le_three _) hK)
  have hCE : CΨ * E ≤ Θ * E := mul_le_mul_of_nonneg_right hCΨΘ hEnn
  have hCE0 : 0 ≤ CΨ * E := mul_nonneg hCΨ hEnn
  have hebarΘ : ebar ≤ Θ * ebar := le_mul_of_one_le_left hebar0 hΘ1
  have hS : (1 + ebar + CΨ * E) ^ 9 ≤ Θ ^ 9 * (1 + ebar + E) ^ 9 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 9
    rw [mul_add, mul_add, mul_one]
    exact add_le_add (add_le_add hΘ1 hebarΘ) hCE
  have hZ : (ebar + CΨ * E) * Mosc + D ≤ Θ * 3 * ((ebar + E) * Mosc + δ) := by
    have h2 : (ebar + CΨ * E) * Mosc ≤ Θ * ((ebar + E) * Mosc) := by
      rw [← mul_assoc, mul_add Θ]
      exact mul_le_mul_of_nonneg_right (add_le_add hebarΘ hCE) hMosc0
    have h3 : 0 ≤ Θ * ((ebar + E) * Mosc) :=
      mul_nonneg (by positivity) (mul_nonneg (add_nonneg hebar0 hEnn) hMosc0)
    have h4 : δ ≤ Θ * δ := le_mul_of_one_le_left hδ0 hΘ1
    rw [hD]
    linarith
  have hZ0 : 0 ≤ (ebar + CΨ * E) * Mosc + D :=
    add_nonneg (mul_nonneg (add_nonneg hebar0 hCE0) hMosc0) (by positivity)
  calc 9 ^ d * cubeVolume Q * (C₁ * W * σ * (1 + ebar + CΨ * E) ^ 9 *
        ((ebar + CΨ * E) * Mosc + D))
      ≤ 9 ^ d * cubeVolume Q * (C₁ * W * σ * (Θ ^ 9 * (1 + ebar + E) ^ 9) *
          (Θ * 3 * ((ebar + E) * Mosc + δ))) := by
        have := cubeVolume_pos Q
        exact mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left hS (by positivity)) hZ hZ0 (by positivity)) hV0
    _ = 9 ^ d * C₁ * Θ ^ 10 * 3 * cubeVolume Q * σ * W * patchFactor 9 ebar E *
          ((ebar + E) * Mosc + δ) := by
        rw [patchFactor]
        ring

end AnomalousScaling.LocalStability
