module

public import MatrixChaos.Common.EulerInhom.Gaussian
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.MomentsQ.Product
import MatrixChaos.Common.Euler.MomentsQ.Taylor
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # One-step estimate for an inhomogeneous Euler recursion -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

namespace MatrixChaos

variable {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem inhom_integral_sq_sum_le {ι : Type*} [Fintype ι]
    {f : ι → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 P) {v : ℝ}
    (hv : ∀ i, ∫ ω, f i ω ^ 2 ∂P ≤ v) :
    (∫ ω, (∑ i, f i ω) ^ 2 ∂P) ≤ (Fintype.card ι : ℝ) ^ 2 * v := by
  classical
  have hf₂ (i : ι) : Integrable (fun ω => f i ω ^ 2) P := (hf i).integrable_sq
  have hs : MemLp (fun ω => ∑ i, f i ω) 2 P :=
    memLp_finsetSum _ fun i _ => hf i
  have hsum : Integrable (fun ω => ∑ i, f i ω ^ 2) P :=
    integrable_finsetSum _ fun i _ => hf₂ i
  calc
    _ ≤ ∫ ω, (Fintype.card ι : ℝ) * (∑ i, f i ω ^ 2) ∂P := by
      refine integral_mono hs.integrable_sq (hsum.const_mul _) fun ω => ?_
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun i => f i ω)
    _ ≤ _ := by
      rw [integral_const_mul, integral_finsetSum _ fun i _ => hf₂ i, pow_two, mul_assoc]
      gcongr
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) fun i _ => hv i

private theorem inhom_noise_gaussian
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} {D : Fin m → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hG : HasGaussianLaw (fun ω => (A ω, fun n => D n ω)) P)
    (z : Matrix (Fin d) (Fin d) ℝ) (w : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    HasGaussianLaw (fun ω => A ω * z + ∑ n, D n ω * w n) P := by
  let L : (Matrix (Fin d) (Fin d) ℝ × (Fin m → Matrix (Fin d) (Fin d) ℝ)) →ₗ[ℝ]
      Matrix (Fin d) (Fin d) ℝ :=
    (LinearMap.mulRight ℝ z).comp (LinearMap.fst ℝ _ _) +
      ∑ n, (LinearMap.mulRight ℝ (w n)).comp
        ((LinearMap.proj n).comp (LinearMap.snd ℝ _ _))
  have hg : HasGaussianLaw (E := (Fin d → Fin d → ℝ) × (Fin m → Fin d → Fin d → ℝ))
      (fun ω => (A ω, fun n => D n ω)) P := hG
  let LC : ((Fin d → Fin d → ℝ) × (Fin m → Fin d → Fin d → ℝ)) →L[ℝ]
      (Fin d → Fin d → ℝ) := LinearMap.toContinuousLinearMap L
  have hh := hg.map_fun LC
  have he : (fun ω => A ω * z + ∑ n, D n ω * w n) = fun ω => LC (A ω, fun n => D n ω) := by
    funext ω
    change _ = L (A ω, fun n => D n ω)
    simp only [L, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.proj_apply, LinearMap.mulRight_apply]
  rw [he]
  exact hh

private theorem inhom_noise_entries
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} {D : Fin m → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hG : HasGaussianLaw (fun ω => (A ω, fun n => D n ω)) P)
    (hcA : ∀ i j, ∫ ω, A ω i j ∂P = 0) (hcD : ∀ n i j, ∫ ω, D n ω i j ∂P = 0)
    {K δ R : ℝ} (hK : 1 ≤ K) (hδ : 0 ≤ δ) {ε : Fin m → ℝ}
    (hvA : ∀ i j, ∫ ω, A ω i j ^ 2 ∂P ≤ K * δ)
    (hvD : ∀ n i j, ∫ ω, D n ω i j ^ 2 ∂P ≤ ε n ^ 2 * δ)
    {z : Matrix (Fin d) (Fin d) ℝ} {w : Fin m → Matrix (Fin d) (Fin d) ℝ}
    (hz : frobNorm z ≤ R) (hw : ∀ n, |ε n| * frobNorm (w n) ≤ R)
    (i j : Fin d) :
    let Y := fun ω => A ω * z + ∑ n, D n ω * w n
    (∫ ω, Y ω i j ∂P) = 0 ∧
      (∫ ω, Y ω i j ^ 2 ∂P) ≤ (((m + 1 : ℕ) : ℝ) * d) ^ 2 * K * δ * R ^ 2 := by
  classical
  let X : Option (Fin m) → Ω → Matrix (Fin d) (Fin d) ℝ := fun n => n.elim A D
  let V : Option (Fin m) → Matrix (Fin d) (Fin d) ℝ := fun n => n.elim z w
  let f := fun (p : Option (Fin m) × Fin d) ω => X p.1 ω i p.2 * V p.1 p.2 j
  have hG' : HasGaussianLaw (E := (Fin d → Fin d → ℝ) × (Fin m → Fin d → Fin d → ℝ))
      (fun ω => (A ω, fun n => D n ω)) P := hG
  have hX (n : Option (Fin m)) (l : Fin d) : HasGaussianLaw (fun ω => X n ω i l) P := by
    let row : (Fin d → Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := .proj i
    let entry : (Fin d → Fin d → ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.proj l).comp row
    cases n with
    | none =>
      exact hG'.map_fun (entry.comp (ContinuousLinearMap.fst ℝ (Fin d → Fin d → ℝ)
        (Fin m → Fin d → Fin d → ℝ)))
    | some n =>
      let pick : (Fin m → Fin d → Fin d → ℝ) →L[ℝ] (Fin d → Fin d → ℝ) := .proj n
      exact hG'.map_fun (entry.comp (pick.comp (ContinuousLinearMap.snd ℝ
        (Fin d → Fin d → ℝ) (Fin m → Fin d → Fin d → ℝ))))
  have hf₂ (p : Option (Fin m) × Fin d) : MemLp (f p) 2 P :=
    ((hX p.1 p.2).memLp_two).mul_const _
  have hf₁ (p : Option (Fin m) × Fin d) : Integrable (f p) P :=
    (hX p.1 p.2).integrable.mul_const _
  have hf0 (p : Option (Fin m) × Fin d) : ∫ ω, f p ω ∂P = 0 := by
    obtain ⟨n, l⟩ := p
    cases n <;> simp only [f, X, Option.elim, integral_mul_const, hcA, hcD, zero_mul]
  have hfv (p : Option (Fin m) × Fin d) : ∫ ω, f p ω ^ 2 ∂P ≤ K * δ * R ^ 2 := by
    obtain ⟨n, l⟩ := p
    simp only [f, mul_pow, integral_mul_const]
    cases n with
    | none =>
      exact (mul_le_mul_of_nonneg_right (hvA i l) (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by
          change z l j ^ 2 ≤ R ^ 2
          rw [← sq_abs (z l j)]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_apply_le_frobNorm z l j).trans hz) 2)
          (mul_nonneg (by linarith) hδ))
    | some n =>
      refine (mul_le_mul_of_nonneg_right (hvD n i l) (sq_nonneg _)).trans ?_
      change ε n ^ 2 * δ * w n l j ^ 2 ≤ _
      have h := pow_le_pow_left₀ (mul_nonneg (abs_nonneg (ε n)) (abs_nonneg (w n l j)))
        ((mul_le_mul_of_nonneg_left (abs_apply_le_frobNorm (w n) l j) (abs_nonneg (ε n))).trans
          (hw n)) 2
      rw [mul_pow, sq_abs, sq_abs] at h
      calc
        _ = δ * (ε n ^ 2 * w n l j ^ 2) := by ring
        _ ≤ δ * R ^ 2 := mul_le_mul_of_nonneg_left h hδ
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hδ hK) (sq_nonneg _)
  have he (ω : Ω) : (A ω * z + ∑ n, D n ω * w n) i j = ∑ p, f p ω := by
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp only [f, X, V, Option.elim, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply]
  dsimp only
  simp_rw [he]
  refine ⟨?_, ?_⟩
  · rw [integral_finsetSum _ fun p _ => hf₁ p]
    simp only [hf0, Finset.sum_const_zero]
  · have hh := inhom_integral_sq_sum_le hf₂ hfv
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Nat.cast_mul] at hh
    exact hh.trans_eq (by ring)

private theorem inhom_taylor_with_radius {q R : ℝ} (hq : 2 ≤ q)
    {z y : Matrix (Fin d) (Fin d) ℝ} (hz : frobNorm z ≤ R) :
    (frobNorm (z + y) ^ q + frobNorm (z - y) ^ q) / 2 ≤ frobNorm z ^ q +
      (q * (q - 1) / 2 * (2 : ℝ) ^ (q - 2)) *
        (R ^ (q - 2) * frobNorm y ^ 2 + frobNorm y ^ q) := by
  let t := frobNorm y
  have ht : 0 ≤ t := frobNorm_nonneg _
  have hR : 0 ≤ R := (frobNorm_nonneg _).trans hz
  have hq₂ : 0 ≤ q - 2 := sub_nonneg.mpr hq
  have hA : 0 ≤ q * (q - 1) / 2 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hpow (r : ℝ) (hr : 0 ≤ r) (hzr : frobNorm z + t ≤ 2 * r) :
      (frobNorm z + t) ^ (q - 2) ≤ (2 : ℝ) ^ (q - 2) * r ^ (q - 2) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr]
    exact Real.rpow_le_rpow (add_nonneg (frobNorm_nonneg _) ht) hzr hq₂
  refine (frobNorm_rpow_add_sub_le hq z y).trans ?_
  have hterm : (frobNorm z + t) ^ (q - 2) * t ^ 2 ≤
      (2 : ℝ) ^ (q - 2) * (R ^ (q - 2) * t ^ 2 + t ^ q) := by
    by_cases h : t ≤ R
    · have hp := mul_le_mul_of_nonneg_right (hpow R hR (by linarith)) (sq_nonneg t)
      rw [mul_assoc] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg ht _))
        (Real.rpow_nonneg (by norm_num) _))
    · have hp := mul_le_mul_of_nonneg_right (hpow t ht (by linarith [lt_of_not_ge h])) (sq_nonneg t)
      have he : t ^ (q - 2) * t ^ 2 = t ^ q := by
        rw [← Real.rpow_two, ← Real.rpow_add' ht (by linarith : q - 2 + 2 ≠ 0)]
        congr 1
        ring
      rw [mul_assoc, he] at hp
      exact hp.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hR _) (sq_nonneg _)))
        (Real.rpow_nonneg (by norm_num) _))
  rw [mul_assoc, mul_assoc (q * (q - 1) / 2)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hterm hA) _

/-- After freezing the previous state and the forcing coefficients, the expected moment
grows by at most the step length times the sum of the scaled moments. -/
theorem exists_integral_frobNorm_rpow_inhom_step_le {q : ℝ} (hq : 2 ≤ q) {K L : ℝ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      {A : Ω → Matrix (Fin d) (Fin d) ℝ} {D : Fin m → Ω → Matrix (Fin d) (Fin d) ℝ}
      (_hG : HasGaussianLaw (fun ω => (A ω, fun n => D n ω)) P)
      (_hmG : Measurable (fun ω => (A ω, fun n => D n ω)))
      (_hcA : ∀ i j, ∫ ω, A ω i j ∂P = 0) (_hcD : ∀ n i j, ∫ ω, D n ω i j ∂P = 0)
      {δ : ℝ} (_hδ : 0 ≤ δ) (_hδL : δ ≤ L) (ε : Fin m → ℝ)
      (_hvA : ∀ i j, ∫ ω, A ω i j ^ 2 ∂P ≤ K * δ)
      (_hvD : ∀ n i j, ∫ ω, D n ω i j ^ 2 ∂P ≤ ε n ^ 2 * δ)
      (z : Matrix (Fin d) (Fin d) ℝ) (w : Fin m → Matrix (Fin d) (Fin d) ℝ),
      let Y := fun ω => z + (A ω * z + ∑ n, D n ω * w n)
      Integrable (fun ω => frobNorm (Y ω) ^ q) P ∧
        (∫ ω, frobNorm (Y ω) ^ q ∂P) ≤ frobNorm z ^ q +
          c * δ * (frobNorm z ^ q + ∑ n, |ε n| ^ q * frobNorm (w n) ^ q) := by
  classical
  have hq0 : 0 < q := by linarith
  obtain ⟨b₂, hb₂, H₂⟩ := exists_integral_frobNorm_rpow_le_of_gaussian (d := d) (q := 2) le_rfl
  obtain ⟨bq, hbq, Hq⟩ := exists_integral_frobNorm_rpow_le_of_gaussian (d := d) hq
  let H := (((m + 1 : ℕ) : ℝ) * d) ^ 2 * K
  let a := q * (q - 1) / 2 * (2 : ℝ) ^ (q - 2)
  let c := a * (b₂ * H + bq * H ^ (q / 2) * L ^ (q / 2 - 1))
  have hH : 0 ≤ H := by positivity
  have ha : 0 ≤ a := by
    dsimp [a]
    exact mul_nonneg (div_nonneg (mul_nonneg hq0.le (by linarith)) (by norm_num)) (by positivity)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨c, hc, ?_⟩
  intro Ω _ P A D hG hmG hcA hcD δ hδ hδL ε hvA hvD z w
  have := hG.isProbabilityMeasure
  let S := frobNorm z ^ q + ∑ n, |ε n| ^ q * frobNorm (w n) ^ q
  let R := S ^ q⁻¹
  have hs : 0 ≤ S := add_nonneg (Real.rpow_nonneg (frobNorm_nonneg _) _)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (frobNorm_nonneg _) _))
  have hR : 0 ≤ R := Real.rpow_nonneg hs _
  have hRq : R ^ q = S := Real.rpow_inv_rpow hs hq0.ne'
  have hz : frobNorm z ≤ R := by
    rw [← Real.rpow_le_rpow_iff (frobNorm_nonneg _) hR hq0, hRq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (frobNorm_nonneg _) _))
  have hw (n : Fin m) : |ε n| * frobNorm (w n) ≤ R := by
    rw [← Real.rpow_le_rpow_iff (mul_nonneg (abs_nonneg _) (frobNorm_nonneg _)) hR hq0,
      hRq, Real.mul_rpow (abs_nonneg _) (frobNorm_nonneg _)]
    exact (Finset.single_le_sum (f := fun n => |ε n| ^ q * frobNorm (w n) ^ q)
      (fun _ _ => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (frobNorm_nonneg _) _)) (Finset.mem_univ n)).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg (frobNorm_nonneg _) _))
  have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let Y := fun ω => A ω * z + ∑ n, D n ω * w n
  have hY : HasGaussianLaw Y P := inhom_noise_gaussian hG z w
  have hmY : Measurable Y := (hmG.fst.mul_const z).add
    (Finset.measurable_fun_sum _ fun n _ => ((measurable_pi_apply n).comp hmG.snd).mul_const (w n))
  have hy (i j : Fin d) := inhom_noise_entries hG hcA hcD hK hδ hvA hvD hz hw i j
  have hmean (i j : Fin d) : ∫ ω, Y ω i j ∂P = 0 := (hy i j).1
  have hv (i j : Fin d) : ∫ ω, Y ω i j ^ 2 ∂P ≤ H * δ * R ^ 2 := (hy i j).2
  obtain ⟨hi₂, h₂⟩ := H₂ hY hmean hv
  obtain ⟨hiq, hq'⟩ := Hq hY hmean hv
  norm_num [Real.rpow_two] at hi₂ h₂
  have hδq : δ ^ (q / 2) ≤ L ^ (q / 2 - 1) * δ := by
    calc
      _ = δ ^ (q / 2 - 1) * δ := by
        conv_rhs =>
          arg 2
          rw [← Real.rpow_one δ]
        rw [← Real.rpow_add' hδ (by linarith : q / 2 - 1 + 1 ≠ 0)]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ hδL (by linarith)) hδ
  have hq'' : (∫ ω, frobNorm (Y ω) ^ q ∂P) ≤
      bq * H ^ (q / 2) * L ^ (q / 2 - 1) * δ * S := by
    refine hq'.trans ?_
    rw [Real.mul_rpow (mul_nonneg hH hδ) (sq_nonneg _), Real.mul_rpow hH hδ,
      ← Real.rpow_natCast, ← Real.rpow_mul hR]
    norm_num [mul_div_cancel₀, hRq]
    calc
      _ ≤ bq * (H ^ (q / 2) * (L ^ (q / 2 - 1) * δ) * S) := by gcongr
      _ = _ := by ring
  have hR₂ : R ^ (q - 2) * R ^ 2 = S := by
    rw [← Real.rpow_two, ← Real.rpow_add' hR (by linarith : q - 2 + 2 ≠ 0)]
    simpa only [sub_add_cancel] using hRq
  let g := fun ω => frobNorm z ^ q + a * (R ^ (q - 2) * frobNorm (Y ω) ^ 2 + frobNorm (Y ω) ^ q)
  have hg : Integrable g P := (integrable_const _).add (((hi₂.const_mul _).add hiq).const_mul _)
  let φ := fun y : Matrix (Fin d) (Fin d) ℝ => frobNorm (z + y) ^ q
  have hmφ : Measurable φ := (continuous_frobNorm_rpow hq0.le).measurable.comp
    (measurable_id.const_add _)
  obtain ⟨hint, hbound⟩ := integrable_integral_le_of_symmetrized hmY
    (identDistrib_neg_of_centredGaussian hY hmean) hmφ
    (fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _) hg
    (fun ω => by simpa only [φ, g, a, sub_eq_add_neg] using inhom_taylor_with_radius hq (y := Y ω) hz)
  refine ⟨hint, hbound.trans ?_⟩
  change (∫ ω, frobNorm z ^ q + a * (R ^ (q - 2) * frobNorm (Y ω) ^ 2 + frobNorm (Y ω) ^ q) ∂P) ≤ _
  have hscaled : Integrable (fun ω => R ^ (q - 2) * frobNorm (Y ω) ^ 2) P := hi₂.const_mul _
  have hadded : Integrable (fun ω => R ^ (q - 2) * frobNorm (Y ω) ^ 2 + frobNorm (Y ω) ^ q) P :=
    hscaled.fun_add hiq
  rw [integral_add (integrable_const _) (hadded.const_mul a), integral_const_mul,
    integral_add hscaled hiq, integral_const_mul, integral_const, probReal_univ, one_smul]
  calc
    _ ≤ frobNorm z ^ q + a * (R ^ (q - 2) * (b₂ * (H * δ * R ^ 2)) +
        bq * H ^ (q / 2) * L ^ (q / 2 - 1) * δ * S) := by gcongr
    _ = _ := by
      change _ = frobNorm z ^ q + c * δ * S
      rw [show R ^ (q - 2) * (b₂ * (H * δ * R ^ 2)) =
        b₂ * H * δ * (R ^ (q - 2) * R ^ 2) by ring, hR₂]
      dsimp only [c]
      ring

end MatrixChaos
