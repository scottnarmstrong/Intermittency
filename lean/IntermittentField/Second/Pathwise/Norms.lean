module

public import IntermittentField.Second.Pathwise.Equation
public import IntermittentField.Second.Frac.Mul
import IntermittentField.Second.Compare.Norm
import IntermittentField.Inviscid.Negative.Cells
import IntermittentField.Second.Dirichlet.Linear

/-!
# Norm bookkeeping for the pathwise bound

Euclidean norms of constants and multiples, `L²(D)` norms of bounded fields, the `H^{1/4}(D)` norm of
the unit field `1 · e`, and the intrinsic norm of the forcings `2(T e + h ∇·T)` of Steps 1 and 2
(through `sofrac_mul_le`: multiplication by a bounded Lipschitz field).
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open scoped Matrix Matrix.Norms.Elementwise

variable {d : ℕ}

/-- `|c v| = |c| |v|` for the Euclidean norm. -/
theorem sopath_vecNorm_smul (c : ℝ) (v : Vec d) : vecNorm (c • v) = |c| * vecNorm v := by
  simp [vecNorm, norm_smul]

/-- `∫_D |F|² ≤ M²` for a field with `|F| ≤ M` on the unit cube. -/
theorem sopath_integral_le {F : Vec d → Vec d} {M : ℝ}
    (hF : ∀ x ∈ cube (0 : Vec d) 0, vecNorm (F x) ≤ M) :
    ∫ x in cube (0 : Vec d) 0, vecNormSq (F x) ≤ M ^ 2 := by
  have hvol : volume.real (cube (0 : Vec d) 0) = 1 := by
    simp [Measure.real, sofrac_volume_cube]
  have h1 := integral_mono_of_nonneg (μ := volume.restrict (cube (0 : Vec d) 0))
    (f := fun x ↦ vecNormSq (F x)) (g := fun _ ↦ M ^ 2)
    (Filter.Eventually.of_forall fun x ↦ vecNormSq_nonneg (F x))
    (integrable_const _)
    ((ae_restrict_iff' ivneg_measurableSet_cube).2
      (Filter.Eventually.of_forall fun x hx ↦ by
        show vecNormSq (F x) ≤ M ^ 2
        rw [← vecNorm_sq_eq_vecNormSq]
        exact pow_le_pow_left₀ (vecNorm_nonneg _) (hF x hx) 2))
  refine h1.trans_eq ?_
  rw [setIntegral_const, hvol, one_smul]

/-- `|e| = 1` gives `|h e|² = h²`. -/
theorem sopath_vecNormSq_smul {e : Vec d} (he : e ⬝ᵥ e = 1) (c : ℝ) :
    vecNormSq (c • e) = c ^ 2 := by
  simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul]
  have : ∑ i, e i * e i = 1 := by simpa [dotProduct] using he
  calc ∑ i, c * e i * (c * e i) = c ^ 2 * ∑ i, e i * e i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = c ^ 2 := by rw [this, mul_one]

/-- The `L²(D)` norm of `h` is at most the intrinsic norm of `h e`. -/
theorem sopath_sqrt_le_fullNorm_smul {e : Vec d} (he : e ⬝ᵥ e = 1) (h : Vec d → ℝ) :
    Real.sqrt (∫ x in cube (0 : Vec d) 0, (h x) ^ 2) ≤
      fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) (fun x ↦ h x • e) := by
  refine le_trans (le_of_eq ?_) (sopath_sqrt_le_fullNorm (1 / 4) _)
  simp only [sopath_vecNormSq_smul he]

/-- The unit field `1 · e` has `H^{1/4}(D)` norm at most `1`. -/
theorem sopath_one_e {e : Vec d} (he : e ⬝ᵥ e = 1) (s : ℝ) :
    fracSeminorm s (cube (0 : Vec d) 0) (fun _ ↦ (1 : ℝ) • e) ≠ ⊤ ∧
      fracFullNorm s 0 (cube (0 : Vec d) 0) (fun _ ↦ (1 : ℝ) • e) ≤ 1 := by
  have h0 : fracSeminorm s (cube (0 : Vec d) 0) (fun _ ↦ (1 : ℝ) • e) = 0 := by
    simp [fracSeminorm, vecNormSq, vecDot]
  refine ⟨by rw [h0]; exact ENNReal.zero_ne_top, ?_⟩
  rw [sopath_fullNorm_eq, h0]
  have := sopath_vecNormSq_smul he 1
  simp only [this, one_pow, ENNReal.toReal_zero, add_zero]
  have hvol : volume.real (cube (0 : Vec d) 0) = 1 := by
    simp [Measure.real, sofrac_volume_cube]
  rw [setIntegral_const, hvol]
  simp

/-- `h F ∈ L²(D)` for `h ∈ L²(D)` and a continuous field `F`. -/
theorem sopath_memLp_smul {h : Vec d → ℝ} {F : Vec d → Vec d}
    (hh : MemLp h 2 (volume.restrict (cube (0 : Vec d) 0))) (hF : Continuous F) :
    MemLp (fun x ↦ h x • F x) 2 (volume.restrict (cube (0 : Vec d) 0)) := by
  refine memLp_pi_iff.2 fun i ↦ ?_
  have h1 : MemLp (fun x ↦ F x i * h x) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (sopath_memLp_top_of_continuous (continuous_apply i |>.comp hF)).fun_mul hh
  exact MemLp.ae_eq (Filter.Eventually.of_forall fun y ↦ by simp [mul_comm]) h1

/-- **The forcing `g = 2(T e + h ∇·T)`** (Steps 1 and 2): for `T ∈ C²` with `|Te|, |∇·T| ≤ Θ` and
`Θ`-Lipschitz on `D`, and `h ∈ L²(D)` with `‖h e‖_{H^{1/4}(D)} ≤ a`, `g ∈ L²(D)`, has finite Gagliardo
seminorm and `‖g‖_{H^{1/4}(D)} ≤ K Θ (1 + a)`, `K = K(d)`. -/
theorem sopath_force_norm (d : ℕ) [NeZero d] :
    ∃ K : ℝ, 0 < K ∧ ∀ T : Vec d → Mat d, ContDiff ℝ 2 T → ∀ e : Vec d, e ⬝ᵥ e = 1 →
      ∀ Θ : ℝ, 0 ≤ Θ →
      (∀ x ∈ cube (0 : Vec d) 0, vecNorm (T x *ᵥ e) ≤ Θ) →
      (∀ x ∈ cube (0 : Vec d) 0, ∀ y ∈ cube (0 : Vec d) 0,
        vecNorm (T x *ᵥ e - T y *ᵥ e) ≤ Θ * vecNorm (x - y)) →
      (∀ x ∈ cube (0 : Vec d) 0, vecNorm (sopathDiv T x) ≤ Θ) →
      (∀ x ∈ cube (0 : Vec d) 0, ∀ y ∈ cube (0 : Vec d) 0,
        vecNorm (sopathDiv T x - sopathDiv T y) ≤ Θ * vecNorm (x - y)) →
      ∀ h : Vec d → ℝ, MemLp h 2 (volume.restrict (cube (0 : Vec d) 0)) →
      fracSeminorm (1 / 4) (cube (0 : Vec d) 0) (fun x ↦ h x • e) ≠ ⊤ →
      ∀ a : ℝ, fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) (fun x ↦ h x • e) ≤ a →
      MemLp (fun y ↦ (2 : ℝ) • (T y *ᵥ e + h y • sopathDiv T y)) 2
        (volume.restrict (cube (0 : Vec d) 0)) ∧
      fracSeminorm (1 / 4) (cube (0 : Vec d) 0)
        (fun y ↦ (2 : ℝ) • (T y *ᵥ e + h y • sopathDiv T y)) ≠ ⊤ ∧
      fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0)
        (fun y ↦ (2 : ℝ) • (T y *ᵥ e + h y • sopathDiv T y)) ≤ K * Θ * (1 + a) := by
  obtain ⟨K1, hK1, H⟩ := sofrac_mul_le (d := d) (s := 1 / 4) (by norm_num)
  refine ⟨8 * K1, by positivity, fun T hT e he Θ hΘ hM0 hL0 hM1 hL1 h hh hfin a ha ↦ ?_⟩
  have hc0 : Continuous fun y ↦ (2 : ℝ) • (T y *ᵥ e) :=
    (continuous_const_smul (2 : ℝ)).comp (hT.continuous.matrix_mulVec continuous_const)
  have hc1 : Continuous fun y ↦ (2 : ℝ) • sopathDiv T y :=
    (continuous_const_smul (2 : ℝ)).comp (sopath_div_continuous hT)
  have hΘ' : 0 ≤ 2 * Θ := by positivity
  have hF1M : ∀ x ∈ cube (0 : Vec d) 0, vecNorm ((2 : ℝ) • (T x *ᵥ e)) ≤ 2 * Θ := fun x hx ↦ by
    rw [sopath_vecNorm_smul, abs_of_pos two_pos]; linarith [hM0 x hx]
  have hF1L : ∀ x ∈ cube (0 : Vec d) 0, ∀ y ∈ cube (0 : Vec d) 0,
      vecNorm ((2 : ℝ) • (T x *ᵥ e) - (2 : ℝ) • (T y *ᵥ e)) ≤ (2 * Θ) * vecNorm (x - y) :=
    fun x hx y hy ↦ by
      rw [← smul_sub, sopath_vecNorm_smul, abs_of_pos two_pos]; nlinarith [hL0 x hx y hy]
  have hF2M : ∀ x ∈ cube (0 : Vec d) 0, vecNorm ((2 : ℝ) • sopathDiv T x) ≤ 2 * Θ := fun x hx ↦ by
    rw [sopath_vecNorm_smul, abs_of_pos two_pos]; linarith [hM1 x hx]
  have hF2L : ∀ x ∈ cube (0 : Vec d) 0, ∀ y ∈ cube (0 : Vec d) 0,
      vecNorm ((2 : ℝ) • sopathDiv T x - (2 : ℝ) • sopathDiv T y) ≤ (2 * Θ) * vecNorm (x - y) :=
    fun x hx y hy ↦ by
      rw [← smul_sub, sopath_vecNorm_smul, abs_of_pos two_pos]; nlinarith [hL1 x hx y hy]
  obtain ⟨hone, hone'⟩ := sopath_one_e he (1 / 4)
  obtain ⟨hs1, hn1⟩ := H (fun _ ↦ (1 : ℝ)) (fun y ↦ (2 : ℝ) • (T y *ᵥ e)) e (2 * Θ) (2 * Θ) he
    hΘ' hΘ' (memLp_const 1) hF1M hF1L hone
  obtain ⟨hs2, hn2⟩ := H h (fun y ↦ (2 : ℝ) • sopathDiv T y) e (2 * Θ) (2 * Θ) he hΘ' hΘ' hh
    hF2M hF2L hfin
  have m1 : MemLp (fun x ↦ (1 : ℝ) • ((2 : ℝ) • (T x *ᵥ e))) 2
      (volume.restrict (cube (0 : Vec d) 0)) := sopath_memLp_smul (memLp_const 1) hc0
  have m2 : MemLp (fun x ↦ h x • ((2 : ℝ) • sopathDiv T x)) 2
      (volume.restrict (cube (0 : Vec d) 0)) := sopath_memLp_smul hh hc1
  obtain ⟨hsum, hnsum⟩ := sopath_fullNorm_add_le (s := 1 / 4) m1 m2 hs1 hs2
  have hfun : (fun y ↦ (2 : ℝ) • (T y *ᵥ e + h y • sopathDiv T y)) =
      fun x ↦ (1 : ℝ) • ((2 : ℝ) • (T x *ᵥ e)) + h x • ((2 : ℝ) • sopathDiv T x) := by
    funext x; module
  have hm : MemLp (fun y ↦ (2 : ℝ) • (T y *ᵥ e + h y • sopathDiv T y)) 2
      (volume.restrict (cube (0 : Vec d) 0)) := by rw [hfun]; exact m1.add m2
  rw [hfun]
  refine ⟨m1.add m2, hsum, hnsum.trans ?_⟩
  have hN0 := fracFullNorm_nonneg (1 / 4) 0 (cube (0 : Vec d) 0) (fun x ↦ h x • e)
  have b1 := hn1.trans (mul_le_of_le_one_right (by positivity) hone')
  have b2 := hn2.trans (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ K1 * (2 * Θ + 2 * Θ)))
  nlinarith

end IntermittentField
