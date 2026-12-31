module

public import AnomalousScaling.Model.Core.Cells
public import AnomalousScaling.Model.Core.Model
public import AnomalousScaling.Prelim.Defs.Error
public import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public
import AnomalousScaling.Fresh.InnerBound.Compare
import AnomalousScaling.Fresh.InnerBound.Flux
import AnomalousScaling.Fresh.InnerBound.Solution
import AnomalousScaling.Prelim.HomogModel.ErrorBounds
import AnomalousScaling.Prelim.Pullback.Field

/-!
# Bounds on the inner matrix

AZ Lemma `l.fr.inner` (`06-fresh.tex:213-219`): the inner matrix `Q_V` differs from the identity
by at most a dimensional constant, and by at most a constant multiple of the homogenization error
of the cube `V`. With the moments of that error (Lemma `l.pre.homog`(b)) this gives the bounds
`|Q_V - I| ≤ C` and `‖|Q_V - I|‖_{L^q} ≤ C√(qγ)`, `q ≥ 1`, of (`e.fr.qmom`).
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (matrixNorm vecNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- **AZ Lemma `l.fr.inner`** (bounds on the inner matrix). There is `C(d)` such that for every
cube `V = x + □_l`, every `ν > 0` and every realization of the shells,
`|Q_V - I| ≤ C min{1, 𝓔_{1/16}(V; a_l, σ)}`. The bound holds for every comparator `σ > 0`; AZ
states it at `σ = σ̄_l`. -/
theorem fr_inner_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : ℝ) (hν : 0 < ν) (l : ℤ) (x : Vec d) (ω : ℤ → ShellField d) (σ : ℝ),
      0 < σ →
        matrixNorm (innerMatrix hν l x ω - 1) ≤
          C * min 1 (homogErrorS (1 / 16) 1 x l (coeffField ν l ω).toFun σ) := by
  obtain ⟨C, hC, hcmp⟩ := frInner_exists_compare d
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  set K : ℝ := 18 * d + C with hK
  have hK0 : 0 < K := by positivity
  refine ⟨d * K, mul_pos hd hK0, fun ν hν l x ω σ hσ ↦ ?_⟩
  set a : CoeffField d := (coeffField ν l ω).toFun with ha
  set E := homogErrorS (1 / 16) 1 x l a σ with hE
  have hE0 : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  have hell : IsUniformlyElliptic (cube x l) a :=
    coeffField_isUniformlyElliptic hν l ω (cube_isDomain x l).2.1
  have hrot : rotCube (1 : Mat d) x l = cube x l := by
    have h : matVecMul (1 : Mat d) = id := funext Matrix.one_mulVec
    rw [rotCube, h, Set.image_id]
  have hpull : rigidPull 1 x a = fun y ↦ a (y + x) := funext fun y ↦ by
    have h : matVecMul (1 : Mat d) (y + x) = y + x := Matrix.one_mulVec _
    have ht : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
    rw [rigidPull, h, ht, one_mul, mul_one]
  have hF : IsFamilyOn (cubeFamily l (rigidPull 1 x a)) l (fun y ↦ a (y + x)) :=
    hpull ▸ isFamilyOn_cubeFamily (exists_isFamilyOn_rigidPull (one_mem _) (hrot.symm ▸ hell))
  have hmin : 0 ≤ min 1 E := le_min zero_le_one hE0
  have hunit : ∀ ξ : Vec d, vecNorm ξ = 1 →
      vecNorm (matVecMul (innerMatrix hν l x ω - 1) ξ) ≤ d * K * min 1 E := by
    intro ξ hξ
    obtain ⟨w, hw, hav⟩ := exists_frInner_solution l x hell ξ
    set G := volumeAverageVec (openCubeSet (originCube d (l - 2))) w.toH1Function.grad with hG
    have : IsFiniteMeasure (volumeMeasureOn (openCubeSet (originCube d (l - 2)))) :=
      isFiniteMeasure_restrict.2 (isBounded_openCubeSet _).measure_lt_top.ne
    have hvol : (volume (openCubeSet (originCube d (l - 2)))).toReal =
        ((3 : ℝ) ^ (l - 2)) ^ d := volume_openCubeSet_toReal _
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (l - 2) := zpow_pos (by norm_num) _
    have hQ : matVecMul (innerMatrix hν l x ω - 1) ξ = G := by
      have h1 : matVecMul (innerMatrix hν l x ω) ξ = ξ + G := by
        rw [(eq_innerMatrix_iff hν l x ω _).1 rfl ξ]
        refine (hav (l - 2) (by lia)).trans (funext fun i ↦ ?_)
        have hint : Integrable (fun y ↦ w.toH1Function.grad y i)
            (volume.restrict (openCubeSet (originCube d (l - 2)))) := by
          have hsub : openCubeSet (originCube d (l - 2)) ⊆ openCubeSet (originCube d l) := by
            intro y hy
            rw [mem_openCubeSet_originCube_iff] at hy ⊢
            have h : (3 : ℝ) ^ (l - 2) ≤ 3 ^ l := zpow_le_zpow_right₀ (by norm_num) (by lia)
            exact fun j ↦ ⟨by linarith only [(hy j).1, h], by linarith only [(hy j).2, h]⟩
          exact (memLp_one_iff_integrable.1 (MemLp.mono_exponent
            ((MemLp.eval w.toH1Function.grad_memVectorL2 i).mono_measure
              (Measure.restrict_mono hsub le_rfl)) one_le_two))
        change (volume (openCubeSet (originCube d (l - 2)))).toReal⁻¹ *
            ∫ y in openCubeSet (originCube d (l - 2)), (ξ i + w.toH1Function.grad y i) =
          ξ i + (volume (openCubeSet (originCube d (l - 2)))).toReal⁻¹ *
            ∫ y in openCubeSet (originCube d (l - 2)), w.toH1Function.grad y i
        rw [integral_add (integrable_const _) hint, integral_const, smul_eq_mul, measureReal_def,
          Measure.restrict_apply_univ, mul_add, inv_mul_cancel_left₀]
        rw [hvol]
        exact (pow_pos h3 d).ne'
      have h2 : matVecMul (innerMatrix hν l x ω - 1) ξ =
          matVecMul (innerMatrix hν l x ω) ξ - ξ := by
        have h := Matrix.sub_mulVec (innerMatrix hν l x ω) 1 ξ
        rwa [Matrix.one_mulVec] at h
      rw [h2, h1, add_sub_cancel_left]
    have hξi : ∀ j, |ξ j| ≤ 1 := fun j ↦ by
      have h := PiLp.norm_apply_le (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d)) j
      exact h.trans_eq hξ
    have hw' : ∀ φ : H10Function (openCubeSet (originCube d l)),
        ∫ y in openCubeSet (originCube d l),
          vecDot (matVecMul ((fun y ↦ a (y + x)) y) (ξ + w.toH1Function.grad y))
            (φ.toH1Function.grad y) = 0 := hw
    -- the maximum principle and the faces
    have hfirst : ∀ i, |G i| ≤ 18 * d := by
      intro i
      have hmax := frInner_abs_le_ae hν
        (fun y ζ ↦ vecDot_matVecMul_of_add_swap (coeffField_add_swap ν l ω (y + x)) ζ) hw'
      have hflux := frInner_abs_setIntegral_grad_le (by lia : l - 2 < l) w.toH1Function
        (M := (∑ j, |ξ j|) * (3 : ℝ) ^ l) (by positivity) hmax i
      have hsum : ∑ j, |ξ j| ≤ d :=
        (Finset.sum_le_sum fun j _ ↦ hξi j).trans_eq (by simp)
      have hl : (3 : ℝ) ^ l = 9 * 3 ^ (l - 2) := by
        rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
        ring
      have hpow : ((3 : ℝ) ^ (l - 2)) ^ d =
          3 ^ (l - 2) * ((3 : ℝ) ^ (l - 2)) ^ (d - 1) :=
        (mul_pow_sub_one (NeZero.ne d) _).symm
      change |(volume (openCubeSet (originCube d (l - 2)))).toReal⁻¹ *
        ∫ y in openCubeSet (originCube d (l - 2)), w.toH1Function.grad y i| ≤ _
      rw [hvol, abs_mul, abs_of_pos (inv_pos.2 (pow_pos h3 d)),
        inv_mul_le_iff₀ (pow_pos h3 d)]
      refine hflux.trans ?_
      rw [hl, hpow]
      have := mul_le_mul_of_nonneg_right hsum
        (by positivity : (0 : ℝ) ≤ 18 * 3 ^ (l - 2) * ((3 : ℝ) ^ (l - 2)) ^ (d - 1))
      linear_combination this
    have hG' : ∀ i, |G i| ≤ K * min 1 E := by
      intro i
      rcases le_total E 1 with h | h
      · rw [min_eq_right h]
        exact (hcmp l _ _ hF σ hσ ξ hξ w hw' h i).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hE0)
      · rw [min_eq_left h, mul_one]
        exact (hfirst i).trans (le_add_of_nonneg_right hC.le)
    rw [hQ]
    have hsum : vecNorm G ≤ ∑ i, |G i| := by
      refine (pow_le_pow_iff_left₀ (Book.Ch02.vecNorm_nonneg _)
        (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) two_ne_zero).1 ?_
      rw [Book.Ch02.vecNorm_sq_eq_vecNormSq]
      change ∑ i, G i * G i ≤ _
      simp only [← abs_mul_abs_self (G _), ← sq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (G i)
    refine hsum.trans ((Finset.sum_le_sum fun i _ ↦ hG' i).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv ↦ ?_
  exact hunit v.ofLp hv

/-- **The moments of the inner matrix** (`e.fr.qmom`): there are `C` and a threshold for `γ`,
depending only on `d` and `c_*`, such that for every cube `V = x + □_l` and every realization of
the shells `|Q_V - I| ≤ C`, and `‖|Q_V - I|‖_{L^q} ≤ C√(qγ)` for every `q ≥ 1`. -/
theorem fr_inner_moment (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
        ∀ (l : ℤ) (x : Vec d),
          (∀ ω, matrixNorm (innerMatrix M.nu_pos l x ω - 1) ≤ C) ∧
          ∀ q : ℝ, 1 ≤ q →
            ∫⁻ ω, ENNReal.ofReal (matrixNorm (innerMatrix M.nu_pos l x ω - 1)) ^ q
              ∂M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ)) ^ q := by
  obtain ⟨A, hA, hbound⟩ := fr_inner_bound d
  obtain ⟨B, δ, hB, hδ, hmom⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  set C := max 1 (max A (max (A * B * 16) (A * Real.sqrt B))) with hCdef
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hABC : A * B * 16 ≤ C :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hAsC : A * Real.sqrt B ≤ C :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨C, min δ (1 / 256), le_max_left _ _,
    ⟨lt_min hδ.1 (by norm_num), min_le_right _ _⟩, fun γ M hM hrot hγ l x ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  set σ : ℝ := (Annealed.sigmaBar M l : ℝ) with hσdef
  have hσ : 0 < σ := (Annealed.sigmaBar M l).2
  have hQ := fun ω ↦ hbound M.nu M.nu_pos l x ω σ hσ
  have hQA : ∀ ω, matrixNorm (innerMatrix M.nu_pos l x ω - 1) ≤ A := fun ω ↦
    (hQ ω).trans (mul_le_of_le_one_right hA.le (min_le_left _ _))
  refine ⟨fun ω ↦ (hQA ω).trans hAC, fun q hq ↦ ?_⟩
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  rcases le_or_gt q (B * γ)⁻¹ with hqB | hqB
  · have hs : (1 / 16 : ℝ) ∈ Set.Icc (8 * γ) 1 := by
      have := hγ.trans (min_le_right _ _)
      exact ⟨by linarith only [this], by norm_num⟩
    have hE := (hmom γ M hM hrot (hγ.trans (min_le_left _ _)) l (1 / 16) hs 1 (one_mem _) x).2
      q hq hqB
    have hpt : ∀ ω, ENNReal.ofReal (matrixNorm (innerMatrix M.nu_pos l x ω - 1)) ^ q ≤
        ENNReal.ofReal A ^ q * ENNReal.ofReal
          (homogErrorS (1 / 16) 1 x l (coeffField M.nu l ω).toFun σ) ^ q := fun ω ↦ by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0, ← ENNReal.ofReal_mul hA.le]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        ((hQ ω).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hA.le))) hq0
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top)]
    refine (mul_le_mul_right hE _).trans ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0, ← ENNReal.ofReal_mul hA.le]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) hq0
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hABC (Real.sqrt_nonneg _))
    ring
  · have h1 : 1 ≤ Real.sqrt B * Real.sqrt (q * γ) := by
      rw [← Real.sqrt_mul (zero_le_one.trans hB), Real.one_le_sqrt]
      rw [inv_lt_iff_one_lt_mul₀ (mul_pos (zero_lt_one.trans_le hB) hγ0)] at hqB
      linear_combination hqB.le
    have hAle : A ≤ C * Real.sqrt (q * γ) := calc
      A ≤ A * (Real.sqrt B * Real.sqrt (q * γ)) := le_mul_of_one_le_right hA.le h1
      _ = A * Real.sqrt B * Real.sqrt (q * γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAsC (Real.sqrt_nonneg _)
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (C * Real.sqrt (q * γ)) ^ q)
      fun ω ↦ ENNReal.rpow_le_rpow
        (ENNReal.ofReal_le_ofReal ((hQA ω).trans hAle)) hq0).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]

end AnomalousScaling
