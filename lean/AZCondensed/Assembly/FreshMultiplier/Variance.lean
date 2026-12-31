module

public import AZCondensed.Fresh.Multiplier2.VectorMoments
import AZCondensed.Fresh.Covariance2.Covariance
import AZCondensed.Fresh.Multiplier.Normalization
import AZCondensed.Homogenization.Inputs.Diffusivity
import Algsuperdiff.Section5.Support.VecGauge

/-! Normalize the one-shell covariance contractions at the fresh cutoff. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Book.Ch02 (vecNorm)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Assembly

open Fresh.Multiplier Fresh.Multiplier2

private theorem fresh_covariance_rescale_error {s a b w z E F : ℝ} (hs : 0 ≤ s)
    (hE : |a - w| + |b - w| ≤ E) (hF : |s * w - z| ≤ F) :
    |s * a - z| + |s * b - z| ≤ s * E + 2 * F := by
  have ha : |s * a - z| ≤ s * |a - w| + F := by
    rw [show s * a - z = s * (a - w) + (s * w - z) by ring]
    exact (abs_add_le ..).trans (by rw [abs_mul, abs_of_nonneg hs]; gcongr)
  have hb : |s * b - z| ≤ s * |b - w| + F := by
    rw [show s * b - z = s * (b - w) + (s * w - z) by ring]
    exact (abs_add_le ..).trans (by rw [abs_mul, abs_of_nonneg hs]; gcongr)
  linarith only [ha, hb, mul_le_mul_of_nonneg_left hE hs,
    show s * (|a - w| + |b - w|) = s * |a - w| + s * |b - w| by ring]

/-- Equation (4.44), the proof of Proposition 4.5. Apply the scalar approximation and the one-shell
covariance estimate to the normalized loading. -/
theorem fresh_shell_variance (d : ℕ) [NeZero d] (hd : 2 ≤ d) (J : ℕ)
    (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * (g : ℝ) ≤ 1 →
    let L : ℤ := m - g
    molecularRatio M.nu γ cstar L ≤ lam / (blockLength γ : ℝ) →
    ∀ U : Set (Vec d), NullMeasurableSet U volume → U ⊆ cube 0 m → 0 < volume U →
    (∀ x ∈ U, ∀ y ∈ U, vecNorm (x - y) ≤ Real.sqrt d * (3 : ℝ) ^ L) →
    (∀ x ∈ U, ∀ y ∈ frontier (cube 0 m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x - y)) →
    ∀ v : Vec d, vecNorm v = 1 →
    ∀ k : ℤ, L < k → k ≤ m →
    let Xk := freshShellVector M m L k U v
    |(∫ ω, vecNorm (Xk ω) ^ 2 ∂M.P.toMeasure) - γ * Real.log 3| +
      |((d : ℝ) + 2) * (∫ ω, vecDot v (Xk ω) ^ 2 ∂M.P.toMeasure) - γ * Real.log 3| ≤
      C * γ * ((3 : ℝ) ^ ((L : ℝ) - k) + (3 : ℝ) ^ (((k : ℝ) - m) * d / 2) +
        (1 + lam) / (blockLength γ : ℝ)) := by
  have scalar := sigmaBar_approximation d hd
  obtain ⟨A, β, hA, hβ, _, hn⟩ :=
    exists_abs_fresh_shell_normalization_sub_one_le_of_inputs hd J cstar hcstar scalar
  obtain ⟨_, _, hscalar⟩ := scalar
  obtain ⟨_, α, _, hα, hαmax, hs⟩ := hscalar cstar hcstar.1 hcstar.2
  obtain ⟨B, hB, hcov⟩ := one_shell_covariance (d := d)
  let N := (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ))
  have hN : 0 < N := mul_pos (by norm_num) (Real.rpow_pos_of_pos hcstar.1 _)
  let C := (3 * N) ^ 2 * B * (1 + Real.sqrt d) + 2 * A * Real.log 3
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨C, min α β, by dsimp [C]; positivity, lt_min hα hβ, (min_le_left _ _).trans hαmax, ?_⟩
  intro lam hlam γ hγ hγmax M hM hR m g hg hgmax p hp hscale L hρ U hU hUQ hUpos hdiam hint v hv k hk hkm Xk
  let σ := sigmaBar M L
  let r := (3 : ℝ) ^ (γ * (k : ℝ))
  let q := (σ⁻¹ * r) ^ 2
  let x := (3 : ℝ) ^ ((L : ℝ) - k)
  let y := (3 : ℝ) ^ (((k : ℝ) - m) * d / 2)
  let e := (1 + lam) / (blockLength γ : ℝ)
  have hq : 0 ≤ q := sq_nonneg _
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have he : 0 ≤ e := by
    exact div_nonneg (by positivity) (Int.cast_nonneg (Int.ceil_nonneg (by positivity)))
  have hσ : 0 < σ := (Annealed.sigmaBar_characterization M L).1
  have hγg : γ * g ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ p ^ 2 by nlinarith only [hp])
      (show 0 ≤ γ * g by positivity)
    linarith only [h, hscale, show p ^ 2 * (γ * g) = p ^ 2 * γ * g by ring]
  have hpow : (3 : ℝ) ^ (γ * ((k : ℝ) - L)) ≤ 3 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans_eq (Real.rpow_one 3)
    refine (mul_le_mul_of_nonneg_left ?_ hγ.le).trans hγg
    have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
    simp only [L, Int.cast_sub, Int.cast_natCast]
    linarith only [hkm']
  have hqmax : q ≤ (3 * N) ^ 2 * γ := by
    have hb := (hs γ hγ (hγmax.trans (min_le_left _ _)) M hM hR L).2.2
    have hbase : σ⁻¹ * r ≤ 3 * N * Real.sqrt γ := by
      calc
        _ = (σ⁻¹ * (3 : ℝ) ^ (γ * (L : ℝ))) * (3 : ℝ) ^ (γ * ((k : ℝ) - L)) := by
          dsimp only [r]
          rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
          rw [show γ * (L : ℝ) + γ * ((k : ℝ) - L) = γ * k by ring]
        _ ≤ (N * Real.sqrt γ) * 3 :=
          mul_le_mul hb hpow (by positivity) (mul_nonneg hN.le (Real.sqrt_nonneg _))
        _ = _ := by ring
    calc
      q ≤ (3 * N * Real.sqrt γ) ^ 2 := pow_le_pow_left₀ (by dsimp [r]; positivity) hbase 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hγ.le]
  have hdiam' : Metric.diam ((WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) '' U) ≤
      Real.sqrt d * (3 : ℝ) ^ L := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [dist_eq_norm]
    exact hdiam a ha b hb
  have hdiamScaled : (3 : ℝ) ^ (-k) *
      Metric.diam ((WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) '' U) ≤ Real.sqrt d * x := by
    refine (mul_le_mul_of_nonneg_left hdiam' (by positivity)).trans_eq ?_
    dsimp [x]
    rw [mul_left_comm, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), ← Real.rpow_intCast]
    push_cast
    rw [neg_add_eq_sub]
  have hv' : vecNormSq v = 1 := by rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, hv, one_pow]
  let Z (ω : ℤ → ShellField d) := matVecMul (volumeAverageMat U (oneShellTensor 0 m (ω k))).transpose v
  let t := (3 : ℝ) ^ (-2 * γ * (k : ℝ))
  let a := t * (∫ ω, vecNorm (Z ω) ^ 2 ∂M.P.toMeasure)
  let b := ((d : ℝ) + 2) * t * (∫ ω, vecDot v (Z ω) ^ 2 ∂M.P.toMeasure)
  have hab : |a - cstar * Real.log 3| + |b - cstar * Real.log 3| ≤ B * (Real.sqrt d * x + y) := by
    have hc := hcov γ cstar M hM hR k m hkm v hv' U hU hUQ hUpos hint
    exact (by simpa only [a, b, t, Z, Book.Ch02.vecNorm_sq_eq_vecNormSq] using hc :
      |a - cstar * Real.log 3| + |b - cstar * Real.log 3| ≤
        B * ((3 : ℝ) ^ (-k) * Metric.diam ((WithLp.toLp 2 : Vec d → EuclideanSpace ℝ (Fin d)) '' U) + y)).trans
        (mul_le_mul_of_nonneg_left (add_le_add_left hdiamScaled y) hB.le)
  have hr2 : r ^ 2 = (3 : ℝ) ^ (2 * γ * (k : ℝ)) := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    push_cast
    ring
  have hqrel : q = (3 : ℝ) ^ (2 * γ * (k : ℝ)) / σ ^ 2 := by
    change (σ⁻¹ * r) ^ 2 = _
    rw [mul_pow, inv_pow, hr2, div_eq_mul_inv, mul_comm]
  have hqt : q * t = σ⁻¹ ^ 2 := by
    rw [hqrel, div_eq_mul_inv, mul_right_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    rw [show 2 * γ * (k : ℝ) + -2 * γ * (k : ℝ) = 0 by ring, Real.rpow_zero, one_mul, inv_pow]
  have herr : |q * (cstar * Real.log 3) - γ * Real.log 3| ≤ γ * Real.log 3 * (A * e) := by
    have hn' := hn lam hlam γ hγ (hγmax.trans (min_le_right _ _)) M hM hR m g hg hgmax p hp hscale hρ k hk hkm
    have hqγ : cstar * (3 : ℝ) ^ (2 * γ * (k : ℝ)) / (γ * σ ^ 2) = q * cstar / γ := by
      rw [hqrel]
      field_simp
    rw [hqγ] at hn'
    rw [show q * (cstar * Real.log 3) - γ * Real.log 3 =
      (γ * Real.log 3) * (q * cstar / γ - 1) by field_simp]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ * Real.log 3)]
    exact mul_le_mul_of_nonneg_left (hn'.trans_eq (by dsimp [e]; ring)) (by positivity)
  have hscaleX : ∀ ω, Xk ω = σ⁻¹ • Z ω := fun _ ↦ rfl
  have ha : (∫ ω, vecNorm (Xk ω) ^ 2 ∂M.P.toMeasure) = q * a := by
    simp_rw [hscaleX, Algsuperdiff.Section5.Support.vecNorm_smul, mul_pow, sq_abs, integral_const_mul]
    rw [show q * a = (q * t) * (∫ ω, vecNorm (Z ω) ^ 2 ∂M.P.toMeasure) by dsimp [a]; ring, hqt]
  have hb : ((d : ℝ) + 2) * (∫ ω, vecDot v (Xk ω) ^ 2 ∂M.P.toMeasure) = q * b := by
    simp_rw [hscaleX, vecDot_smul_right, mul_pow, integral_const_mul]
    rw [show q * b = ((d : ℝ) + 2) * ((q * t) * (∫ ω, vecDot v (Z ω) ^ 2 ∂M.P.toMeasure)) by dsimp [b]; ring,
      hqt]
  rw [ha, hb]
  refine (fresh_covariance_rescale_error hq hab herr).trans ?_
  calc
    _ ≤ ((3 * N) ^ 2 * γ) * (B * (Real.sqrt d * x + y)) + 2 * (γ * Real.log 3 * (A * e)) := by gcongr
    _ = γ * ((3 * N) ^ 2 * B * (Real.sqrt d * x + y) + (2 * A * Real.log 3) * e) := by ring
    _ ≤ γ * ((3 * N) ^ 2 * B * ((1 + Real.sqrt d) * (x + y + e)) +
        (2 * A * Real.log 3) * (x + y + e)) := by
      gcongr
      · nlinarith only [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hy,
          mul_nonneg (Real.sqrt_nonneg (d : ℝ)) he, hx, he]
      · exact le_add_of_nonneg_left (add_nonneg hx hy)
    _ = C * γ * (x + y + e) := by dsimp [C]; ring

end AZCondensed.Assembly
