module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.freshTensor
public import AZCondensed.Frozen.Defs.sigmaLE
public import Homogenization.CoarseGraining.Definitions
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import AZCondensed.Assembly.Startup.FreshTensor
import AZCondensed.Fresh.AppShell.FreshAverage
import AZCondensed.Fresh.Multiplier.FreshExponential
import AZCondensed.Fresh.Multiplier.Logarithm
import AZCondensed.Fresh.Multiplier.MomentCorrections
import AZCondensed.Fresh.Multiplier.MomentLower
import AZCondensed.Fresh.Multiplier.Past
import AZCondensed.Fresh.Multiplier.Variance
import AZCondensed.Fresh.Multiplier2.LogEstimate
import AZCondensed.Slopes.SecondRemainder.Expectation
import Algsuperdiff.Section5.Support.VecGauge
import AZCondensed.Assembly.FreshMultiplier.Variance

/-! Proof of the fresh multiplier (Proposition 4.5). -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Provider

open Fresh.Multiplier Fresh.Multiplier2
open Assembly (fresh_shell_variance startup_freshTensor_eq_sum_oneShellTensor)
open Book.Ch02 (vecNorm)

private theorem fresh_geometric_sum {s : Finset ℤ} {gap : ℤ → ℤ}
    (hnonneg : ∀ k ∈ s, 0 ≤ gap k) (hinj : Set.InjOn gap (↑s : Set ℤ)) :
    ∑ k ∈ s, (3 : ℝ) ^ (-(gap k : ℝ)) ≤ 3 / 2 := by
  classical
  have hcast (k : ℤ) (hk : k ∈ s) :
      (3 : ℝ) ^ (-(gap k : ℝ)) = (1 / 3 : ℝ) ^ (gap k).toNat := by
    rw [← Real.rpow_natCast, one_div, ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    rw [neg_one_mul]
    have hgap : ((gap k).toNat : ℝ) = (gap k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hnonneg k hk)
    rw [hgap]
  rw [Finset.sum_congr rfl hcast, ← Finset.sum_image]
  · have hs := summable_geometric_of_lt_one (show 0 ≤ (1 / 3 : ℝ) by norm_num)
      (show (1 / 3 : ℝ) < 1 by norm_num)
    refine (hs.sum_le_tsum _ (fun n _ ↦ by positivity)).trans_eq ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · intro j hj k hk he
    exact hinj hj hk (by
      have hh := congrArg (fun n : ℕ ↦ (n : ℤ)) he
      simpa only [Int.toNat_of_nonneg (hnonneg j hj), Int.toNat_of_nonneg (hnonneg k hk)] using hh)

private theorem fresh_covariance_geometric_sum {d J g : ℕ} (hd : 2 ≤ d) (m : ℤ)
    {h lam : ℝ} (hh : 0 < h) (hlam : 0 ≤ lam) (hg : (g : ℝ) ≤ 3 * J * h) :
    let L : ℤ := m - g
    ∑ k ∈ Finset.Ioc L m, ((3 : ℝ) ^ ((L : ℝ) - k) +
      (3 : ℝ) ^ (((k : ℝ) - m) * d / 2) + (1 + lam) / h) ≤ (3 + 3 * J) * (1 + lam) := by
  intro L
  let S := Finset.Ioc L m
  have hS : S.card = g := by simp [S, L, Int.card_Ioc]
  have h₁ : ∑ k ∈ S, (3 : ℝ) ^ ((L : ℝ) - k) ≤ 3 / 2 := by
    refine le_trans (Finset.sum_congr rfl ?_).le
      (fresh_geometric_sum (gap := fun k ↦ k - L) (fun k hk ↦ ?_) (fun j hj k hk e ↦ ?_))
    · intro k _
      simp only [Int.cast_sub, neg_sub]
    · exact sub_nonneg.mpr (Finset.mem_Ioc.mp hk).1.le
    · change j - L = k - L at e
      omega
  have h₂ : ∑ k ∈ S, (3 : ℝ) ^ (((k : ℝ) - m) * d / 2) ≤ 3 / 2 := by
    refine (Finset.sum_le_sum (g := fun k ↦ (3 : ℝ) ^ (-(↑(m - k) : ℝ))) (fun k hk ↦ ?_)).trans
      (fresh_geometric_sum (gap := fun k ↦ m - k) (fun k hk ↦ ?_) (fun j hj k hk e ↦ ?_))
    · have hkm : (k : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Ioc.mp hk).2
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [Int.cast_sub, neg_sub]
      nlinarith [mul_nonneg (sub_nonneg.mpr hkm) (sub_nonneg.mpr hd')]
    · exact sub_nonneg.mpr (Finset.mem_Ioc.mp hk).2
    · change m - j = m - k at e
      omega
  change ∑ k ∈ S, _ ≤ _
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hS]
  have hr : (g : ℝ) / h ≤ 3 * J := (div_le_iff₀ hh).2 hg
  rw [mul_div_left_comm]
  nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ 1 + lam by positivity)]

private theorem fresh_log_error_bound {s : Finset ℤ} {p γ d A V B lam : ℝ}
    (hp : 2 ≤ p) (hγ : 0 ≤ γ) (hd : 0 ≤ d) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (hB : 0 ≤ B) (hlam : 0 ≤ lam) (a b E : ℤ → ℝ)
    (ha : ∀ k ∈ s, 0 ≤ a k) (hb : ∀ k ∈ s, 0 ≤ b k)
    (hvar : ∀ k ∈ s, a k + b k ≤ V * γ * E k)
    (hE : ∑ k ∈ s, E k ≤ B * (1 + lam)) :
    A * p ^ 2 * γ + p / 2 * ∑ k ∈ s, (a k + (p - 2) / (d + 2) * b k) ≤
      (1 + A + V * B) * (1 + lam) * p ^ 2 * γ := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hfrac : (p - 2) / (d + 2) ≤ p := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [hp, mul_nonneg hd hp0]
  have hterm (k : ℤ) (hk : k ∈ s) :
      a k + (p - 2) / (d + 2) * b k ≤ (p * (V * γ)) * E k := by
    calc
      _ ≤ p * a k + p * b k :=
        add_le_add (le_mul_of_one_le_left (ha k hk) hp1) (mul_le_mul_of_nonneg_right hfrac (hb k hk))
      _ = p * (a k + b k) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hvar k hk) hp0).trans_eq (by ring)
  calc
    _ ≤ A * p ^ 2 * γ + p / 2 * ((p * (V * γ)) * ∑ k ∈ s, E k) := by
      have hs := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at hs
      exact add_le_add_right (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ p / 2)) _
    _ ≤ A * p ^ 2 * γ + p / 2 * ((p * (V * γ)) * (B * (1 + lam))) := by gcongr
    _ ≤ _ := by
      have h₀ : 0 ≤ p ^ 2 * γ := by positivity
      have h₃ : 0 ≤ V * B := by positivity
      nlinarith only [mul_nonneg (mul_nonneg hA hlam) h₀,
        mul_nonneg (mul_nonneg h₃ (show 0 ≤ 1 + lam by positivity)) h₀,
        mul_nonneg (show 0 ≤ 1 + lam by positivity) h₀]

/-- Interior averages of the fresh shells. For a fixed dimensional `J ≥ 64`,
`C` and the smallness threshold may depend on `d, c*` (including the fixed
dimensional choice of `J`). The conditional expectation of the nonnegative
moment is finite almost surely, even for an arbitrary measurable `η`. -/
theorem fresh_multiplier (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * (g : ℝ) ≤ 1 →
    let L : ℤ := m - g
    molecularRatio M.nu γ cstar L ≤ lam / (blockLength γ : ℝ) →
    ∀ U : Set (Vec d), NullMeasurableSet U volume → U ⊆ cube 0 m → 0 < volume U →
    (∀ x ∈ U, ∀ y ∈ U, Book.Ch02.vecNorm (x - y) ≤ Real.sqrt d * (3 : ℝ) ^ L) →
    (∀ x ∈ U, ∀ y ∈ frontier (cube 0 m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - y)) →
    ∀ η : (ℤ → ShellField d) → Vec d, Measurable[sigmaLE M L] η →
    let X := condLExp (sigmaLE M L) M.P.toMeasure.completion
      (fun ω ↦ ENNReal.ofReal
        (Book.Ch02.vecNorm (matVecMul (matTranspose
          (1 + volumeAverageMat U (freshTensor M 0 m g ω))) (η ω)) ^ p))
    ∀ᵐ ω ∂M.P.toMeasure.completion,
      X ω < ⊤ ∧
      |(X ω).toReal - (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ)) * Book.Ch02.vecNorm (η ω) ^ p| ≤
        C * (1 + lam) * p ^ 2 * γ * Book.Ch02.vecNorm (η ω) ^ p := by
  let : NeZero d := ⟨by omega⟩
  have fresh_moments :=
    eLpNorm_average_fresh_tensor_le_of_inputs (d := d) startup_freshTensor_eq_sum_oneShellTensor cstar hcstar
  obtain ⟨V, α, hV, hα, hαmax, hvar⟩ := fresh_shell_variance d hd J cstar hcstar
  obtain ⟨A, β, hA, hβ, _, hlog⟩ :=
    abs_log_fresh_moment_sub_growth_le_covariance_errors_of_inputs hd J cstar hcstar fresh_moments
  obtain ⟨K, δ, hK, hδ, _, hmom⟩ := fresh_shell_vector_moments_of_inputs hd J cstar hcstar fresh_moments
  obtain ⟨D, ε, hD, hε, _, hexp⟩ := exists_integral_exp_fresh_vector_le_of_inputs J cstar hcstar fresh_moments
  obtain ⟨τ, hτ, _, hcond⟩ := condLExp_fresh_average_rpow_ae_eq_of_inputs cstar fresh_moments hcstar
  let γ₀ := min α (min β (min δ (min ε τ)))
  let B := max (1 + K * Real.sqrt 2 * Real.sqrt D) 3
  let C := B * (1 + A + V * (3 + 3 * J))
  have hB : 0 ≤ B := (show (0 : ℝ) ≤ 3 by norm_num).trans (le_max_right _ _)
  have hC : 1 ≤ C := by
    dsimp [C]
    have hB' : 1 ≤ B := (show (1 : ℝ) ≤ 3 by norm_num).trans (le_max_right _ _)
    exact one_le_mul_of_one_le_of_one_le hB' (by
      have h : 0 ≤ V * (3 + 3 * (J : ℝ)) := by positivity
      linarith)
  refine ⟨C, γ₀, hC, lt_min hα (lt_min hβ (lt_min hδ (lt_min hε hτ))),
    (min_le_left _ _).trans hαmax, ?_⟩
  intro lam hlam γ hγ hγ₀ M hM hR m g hg hgmax p hp hscale L hρ U hU hUQ hUpos hdiam hint η hη X
  have hγα : γ ≤ α := hγ₀.trans (min_le_left _ _)
  have hγβ : γ ≤ β := (le_min_iff.mp (le_min_iff.mp hγ₀).2).1
  have hγδ : γ ≤ δ := (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hγ₀).2).2).1
  have hγετ : γ ≤ min ε τ := (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hγ₀).2).2).2
  have hgR : (g : ℝ) ≤ 3 * J * (blockLength γ : ℝ) := by exact_mod_cast hgmax
  have hh : 0 < (blockLength γ : ℝ) := by
    by_contra! h
    have hg' : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
    have hJ' : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
    exact (not_le_of_gt hg') (hgR.trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (by norm_num) hJ').le h))
  have hp0 : 0 ≤ p := by linarith
  have hscale' : p * Real.sqrt (γ * g) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow, ← mul_assoc]
    exact hscale
  have hgrowth : growthExponent d p ≤ p ^ 2 := by
    unfold growthExponent
    apply (div_le_iff₀ (by positivity)).2
    have hd' : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
    nlinarith [mul_nonneg hd' (mul_nonneg hp0 (show 0 ≤ p - 1 by linarith))]
  let μ := M.P.toMeasure
  let b := (3 : ℝ) ^ (growthExponent d p * γ * (g : ℝ))
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hb₃ : b ≤ 3 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans_eq (Real.rpow_one 3)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgrowth hγ.le) (by positivity)).trans hscale
  have hlogb : Real.log b = Real.log 3 * growthExponent d p * γ * (g : ℝ) := by
    dsimp [b]
    rw [Real.log_rpow (by norm_num)]
    ring
  let f (v : Vec d) (ω : ℤ → ShellField d) :=
    vecNorm (matVecMul (matTranspose (1 + volumeAverageMat U (freshTensor M 0 m g ω))) v) ^ p
  let S := Finset.Ioc L m
  have hsum := fresh_covariance_geometric_sum hd m hh hlam hgR
  have hunit (v : Vec d) (hv : vecNorm v = 1) :
      Integrable (f v) μ ∧ |(∫ ω, f v ω ∂μ) - b| ≤ C * (1 + lam) * p ^ 2 * γ := by
    let T (ω : ℤ → ShellField d) := matVecMul (volumeAverageMat U (freshTensor M 0 m g ω)).transpose v
    let e := WithLp.toLp 2 v
    let Y (ω : ℤ → ShellField d) := WithLp.toLp 2 (T ω)
    have he : ‖e‖ = 1 := hv
    have hf (ω : ℤ → ShellField d) : f v ω = ‖e + Y ω‖ ^ p := by
      have h := Matrix.add_mulVec (1 : Mat d) (volumeAverageMat U (freshTensor M 0 m g ω)).transpose v
      rw [Matrix.one_mulVec] at h
      change vecNorm (matVecMul (matTranspose (1 + volumeAverageMat U (freshTensor M 0 m g ω))) v) ^ p =
        vecNorm (v + T ω) ^ p
      rw [show matTranspose (1 + volumeAverageMat U (freshTensor M 0 m g ω)) =
        1 + (volumeAverageMat U (freshTensor M 0 m g ω)).transpose by
          exact (Matrix.transpose_add _ _).trans (by rw [Matrix.transpose_one])]
      exact congrArg (fun x ↦ vecNorm x ^ p) h
    have hm q hq := hmom lam hlam γ hγ hγδ M hM hR m g hg hgmax p hp hscale hρ U hU hUQ
      hUpos hdiam hint v hv q hq
    let F := (WithLp.linearEquiv 2 ℝ (Vec d)).symm.toLinearMap
    have hF : Continuous F := PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)
    have hsumY (ω : ℤ → ShellField d) : Y ω = ∑ k ∈ S, F (freshShellVector M m L k U v ω) := by
      rw [← map_sum, sum_freshShellVector_eq M m g hU hUQ v]
      rfl
    obtain ⟨_, hs⟩ := fresh_shell_vectors_indep_symmetric_centered M m L U hU hUQ v
    have hs' (k : ℤ) (hk : k ∈ S) :
        IdentDistrib (fun ω ↦ F (freshShellVector M m L k U v ω))
          (fun ω ↦ -F (freshShellVector M m L k U v ω)) μ μ := by
      simpa only [Function.comp_def, map_neg] using (hs ⟨k, hk⟩).1.comp hF.measurable
    have hYm : AEStronglyMeasurable Y μ := by
      exact (Finset.aestronglyMeasurable_fun_sum S
        (fun k hk ↦ (hs' k hk).aemeasurable_fst.aestronglyMeasurable)).congr
          (Filter.Eventually.of_forall fun ω ↦ (hsumY ω).symm)
    have hY : MemLp Y 2 μ := (memLp_two_iff_integrable_sq_norm hYm).2 (by
      change Integrable (fun ω ↦ vecNorm (T ω) ^ (2 : ℕ)) μ
      simpa only [Real.rpow_ofNat] using (hm 2 (by norm_num)).2.1)
    have hYzero : (∫ ω, Y ω ∂μ) = 0 := by
      simp_rw [hsumY]
      rw [integral_finsetSum _ (fun k hk ↦ Integrable.mono' (hm 1 le_rfl |>.1 k
        (Finset.mem_Ioc.mp hk).1 (Finset.mem_Ioc.mp hk).2).1 (hs' k hk).aemeasurable_fst.aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by rw [Real.rpow_one]; rfl))]
      exact Finset.sum_eq_zero fun k hk ↦ integral_eq_zero_of_identDistrib_neg (hs' k hk)
    obtain ⟨hexpi, hexpb⟩ := hexp γ hγ (le_min_iff.mp hγετ).1 M hM hR lam hlam m g p U v hg hgR hp
      hscale hρ hU hUQ hUpos hint hdiam hv
    have h2 : Real.sqrt (∫ ω, ‖Y ω‖ ^ 2 ∂μ) ≤ K * Real.sqrt 2 * Real.sqrt (γ * g) := by
      change Real.sqrt (∫ ω, vecNorm (T ω) ^ (2 : ℕ) ∂μ) ≤ _
      simpa only [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, mul_assoc,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] using (hm 2 (by norm_num)).2.2
    obtain ⟨hfi, hei, hupper⟩ := max_integral_norm_add_rpow_integral_exp_le_scale
      hp0 he hY hexpi h2 (Real.sqrt_le_sqrt hexpb)
    have hpos := (one_le_integral_norm_add_rpow_and_exp (show 1 ≤ p by linarith) he
      (hY.integrable (by norm_num)) hYzero hfi hei).1
    simp_rw [← hf] at hfi hupper hpos
    have haf : (∫ ω, f v ω ∂μ) ≤ B := by
      refine (le_max_left _ _).trans (hupper.trans ?_)
      apply le_trans _ (le_max_left _ _)
      calc
        _ = 1 + (K * Real.sqrt 2 * Real.sqrt D) * (p * Real.sqrt (γ * g)) := by ring
        _ ≤ _ := by
          simpa only [mul_one] using add_le_add_right (mul_le_mul_of_nonneg_left hscale'
            (show 0 ≤ K * Real.sqrt 2 * Real.sqrt D by positivity)) 1
    have hl := hlog lam hlam γ hγ hγβ M hM hR m g hg hgmax p hp hscale hρ U hU hUQ
      hUpos hdiam hint v hv
    change |Real.log (∫ ω, ‖e + Y ω‖ ^ p ∂μ) - _| ≤ _ at hl
    simp_rw [← hf, ← hlogb] at hl
    have hlogerr : |Real.log (∫ ω, f v ω ∂μ) - Real.log b| ≤
        (1 + A + V * (3 + 3 * J)) * (1 + lam) * p ^ 2 * γ := by
      refine hl.trans (fresh_log_error_bound hp hγ.le (Nat.cast_nonneg d) hA.le hV.le
        (by positivity) hlam _ _ _ (fun k _ ↦ abs_nonneg _) (fun k _ ↦ abs_nonneg _) ?_ hsum)
      intro k hk
      exact hvar lam hlam γ hγ hγα M hM hR m g hg hgmax p hp hscale hρ U hU hUQ
        hUpos hdiam hint v hv k (Finset.mem_Ioc.mp hk).1 (Finset.mem_Ioc.mp hk).2
    refine ⟨hfi, (abs_sub_le_max_mul_abs_log_sub (zero_lt_one.trans_le hpos) hb).trans ?_⟩
    exact (mul_le_mul (max_le haf (hb₃.trans (le_max_right _ _))) hlogerr (abs_nonneg _) hB).trans_eq
      (by dsimp only [C]; ring)
  have hfdet (v : Vec d) :
      Integrable (f v) μ ∧ |(∫ ω, f v ω ∂μ) - b * vecNorm v ^ p| ≤
        C * (1 + lam) * p ^ 2 * γ * vecNorm v ^ p := by
    by_cases hz : v = 0
    · subst v
      have hzero : vecNorm (0 : Vec d) ^ p = 0 := by
        change ‖WithLp.toLp 2 (0 : Vec d)‖ ^ p = 0
        rw [WithLp.toLp_zero, norm_zero, Real.zero_rpow (by linarith)]
      have hfzero : f 0 = 0 := by
        funext ω
        change vecNorm ((matTranspose (1 + volumeAverageMat U (freshTensor M 0 m g ω))).mulVec 0) ^ p = 0
        rw [Matrix.mulVec_zero, hzero]
      simp [hfzero, hzero]
    let r := vecNorm v
    let u : Vec d := r⁻¹ • v
    have hr : 0 < r := lt_of_le_of_ne (norm_nonneg _) (fun h ↦ hz (by
      simpa using norm_eq_zero.mp (show ‖WithLp.toLp 2 v‖ = 0 from h.symm)))
    have hu : vecNorm u = 1 := by
      change vecNorm (r⁻¹ • v) = 1
      rw [Algsuperdiff.Section5.Support.vecNorm_smul, abs_of_pos (inv_pos.mpr hr), ← show r = vecNorm v from rfl,
        inv_mul_cancel₀ hr.ne']
    have hv : r • u = v := by
      change r • (r⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hfu : f v = fun ω ↦ r ^ p * f u ω := by
      funext ω
      dsimp only [f]
      rw [← hv, show ∀ (A : Mat d), matVecMul A (r • u) = r • matVecMul A u from
        fun A ↦ Matrix.mulVec_smul _ _ _, Algsuperdiff.Section5.Support.vecNorm_smul, abs_of_pos hr]
      exact Real.mul_rpow hr.le (norm_nonneg _)
    obtain ⟨hi, hI⟩ := hunit u hu
    refine ⟨hfu ▸ hi.const_mul _, ?_⟩
    rw [hfu, integral_const_mul, show vecNorm v = r from rfl, mul_comm b,
      ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
    simpa only [mul_comm (r ^ p)] using mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg hr.le p)
  filter_upwards [hcond γ hγ (le_min_iff.mp hγετ).2 M hM hR m g p U hp hU hUQ hUpos hint η hη] with ω hw
  let F : (ℤ → ShellField d) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (f (η ω) y)
  change X ω = ∫⁻ y, F y ∂μ.completion at hw
  obtain ⟨hi, hI⟩ := hfdet (η ω)
  rw [hw.trans (Slopes.remainder_lintegral_completion_eq μ F)]
  change (∫⁻ y, ENNReal.ofReal (f (η ω) y) ∂μ) < ⊤ ∧ _
  have hnonneg (y : ℤ → ShellField d) : 0 ≤ f (η ω) y :=
    Real.rpow_nonneg (norm_nonneg _) _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnonneg)]
  exact ⟨ENNReal.ofReal_lt_top, by
    rw [ENNReal.toReal_ofReal (integral_nonneg hnonneg)]
    exact hI⟩

end AZCondensed.Provider
