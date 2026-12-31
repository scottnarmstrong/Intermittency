module

public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Pairing
public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Stacked
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.SequenceSum

/-! # The pairing of the stacked field with the truncated kernels

Step D3 of `sections/13-bshells.tex` (lines 215–218). By the substitution `w = 3^s y`, `s = r - k`,
the pairing of `F̃` with the difference of two truncated kernels is a sum over the shells of
differences of the pairings `T(n)` of `f`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open AnomalousScaling QuenchedIntermittency.ShellGrowth

namespace QuenchedIntermittency.ShellQuadrupole

variable {d : ℕ}

private theorem integral_dilate_mul_scaledKernel (φ : Vec d → ℝ) (i b : Fin d) (s n : ℤ) :
    ∫ x, φ ((3 : ℝ) ^ s • x) * scaledKernel i b n x = truncPairing φ i b (n - s) := by
  have h3 : (0 : ℝ) < 3 ^ s := by positivity
  have he : (fun x : Vec d ↦ φ ((3 : ℝ) ^ s • x) * scaledKernel i b n x) = fun x ↦
      (fun w ↦ ((3 : ℝ) ^ s) ^ d * (φ w * scaledKernel i b (n - s) w)) ((3 : ℝ) ^ s • x) := by
    funext x
    have h1 : (3 : ℝ) ^ (n - s) * (3 : ℝ) ^ s = (3 : ℝ) ^ n := by
      rw [← zpow_add₀ three_ne_zero, sub_add_cancel]
    simp only [scaledKernel]
    rw [smul_smul, h1, ← h1, mul_pow]
    ring
  rw [he, Measure.integral_comp_smul volume
    (fun w ↦ ((3 : ℝ) ^ s) ^ d * (φ w * scaledKernel i b (n - s) w)), integral_const_mul, Module.finrank_fin_fun,
    abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rfl

/-- The entrywise pairing of `F̃` with the truncated kernels, up to the errors of the end shells
and of the weights `3^{γ(k-r)}`. -/
theorem exists_stacked_pairing (hd : 0 < d) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → Mat d) (B γ : ℝ) (r₀ L J : ℕ) (r : ℤ) (I : Finset ℤ),
      (∀ a b, Continuous fun x ↦ f x a b) → (∀ x a b, |f x a b| ≤ B) →
      (∀ x, f x ≠ 0 → x ∈ cube (0 : Vec d) L \ cube (0 : Vec d) r₀) →
      0 ≤ γ → 1 ≤ J → r₀ + m + J ≤ L → I ⊆ Finset.Ioc (r - 3 * L - 3) r →
      Finset.Icc (r - L) (r - (r₀ + m + J)) ⊆ I → ∀ i b c : Fin d,
      |(∫ x, stackedField f γ r I x b c * (scaledKernel i b (J + 1) x - scaledKernel i b 1 x)) -
          J * ∫ w, f w b c * dipoleKernel i b w| ≤
        C * B * (L + J ^ 2 + γ * J * L * (L + J)) := by
  have h (i b : Fin d) := exists_truncPairing_bounds hd i b
  choose C hC hT using h
  set K := ∑ i, ∑ b, C i b with hK
  have hKC (i b : Fin d) : C i b ≤ K :=
    (Finset.single_le_sum (f := fun b ↦ C i b) (fun b _ ↦ (hC i b).le) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ b, C i b)
        (fun i _ ↦ Finset.sum_nonneg fun b _ ↦ (hC i b).le) (Finset.mem_univ i))
  have hK0 : 0 < K := (hC ⟨0, hd⟩ ⟨0, hd⟩).trans_le (hKC _ _)
  refine ⟨6 * K * (m + 1), by positivity, ?_⟩
  intro f B γ r₀ L J r I hf hB hs hγ hJ hL hI hI' i b c
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 b c)
  obtain ⟨hP, hlow, hstep⟩ := hT i b (fun w ↦ f w b c) B r₀ L (hf b c) hB0 (fun w ↦ hB w b c)
    fun w hw ↦ by
      have h0 : f w ≠ 0 := fun h ↦ hw (by simp only [h, Matrix.zero_apply])
      have h1 := norm_of_mem_shell (hs w h0)
      exact ⟨h1.1, h1.2.le⟩
  set T := truncPairing (fun w ↦ f w b c) i b with hTdef
  have hCB : C i b * B ≤ K * B := mul_le_mul_of_nonneg_right (hKC i b) hB0
  -- the change of variables
  have hcs (s : ℤ) : HasCompactSupport fun x : Vec d ↦ f ((3 : ℝ) ^ s • x) b c := by
    have h3 : (0 : ℝ) < 3 ^ s := by positivity
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d)
      (((3 : ℝ) ^ s)⁻¹ * ((3 : ℝ) ^ L / 2))) fun x hx ↦ ?_
    by_contra h
    have h0 : f ((3 : ℝ) ^ s • x) ≠ 0 := fun h' ↦ h (by rw [h', Matrix.zero_apply])
    have h1 := (norm_of_mem_shell (hs _ h0)).2.le
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h3] at h1
    exact hx (mem_closedBall_zero_iff.2 ((le_inv_mul_iff₀ h3).2 h1))
  have hint (s n : ℤ) : Integrable fun x : Vec d ↦
      f ((3 : ℝ) ^ s • x) b c * scaledKernel i b n x :=
    (((hf b c).comp (continuous_const_smul _)).mul
      (continuous_scaledKernel i b n)).integrable_of_hasCompactSupport (hcs s).mul_right
  have hsum : (∫ x, stackedField f γ r I x b c *
      (scaledKernel i b (J + 1) x - scaledKernel i b 1 x)) =
        ∑ k ∈ I, (3 : ℝ) ^ (γ * ((k : ℝ) - r)) * (T (J + 1 - (r - k)) - T (1 - (r - k))) := by
    simp only [stackedField_apply, Finset.sum_mul]
    have he (k : ℤ) (x : Vec d) : (3 : ℝ) ^ (γ * ((k : ℝ) - r)) * f ((3 : ℝ) ^ (r - k) • x) b c *
        (scaledKernel i b (J + 1) x - scaledKernel i b 1 x) = (3 : ℝ) ^ (γ * ((k : ℝ) - r)) *
          (f ((3 : ℝ) ^ (r - k) • x) b c * scaledKernel i b (J + 1) x -
            f ((3 : ℝ) ^ (r - k) • x) b c * scaledKernel i b 1 x) := by ring
    simp only [he]
    have hi (k : ℤ) : Integrable fun x : Vec d ↦ (3 : ℝ) ^ (γ * ((k : ℝ) - r)) *
        (f ((3 : ℝ) ^ (r - k) • x) b c * scaledKernel i b (J + 1) x -
          f ((3 : ℝ) ^ (r - k) • x) b c * scaledKernel i b 1 x) :=
      ((hint _ _).sub (hint _ _)).const_mul _
    rw [integral_finsetSum _ fun k _ ↦ hi k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_sub (hint _ _) (hint _ _),
      integral_dilate_mul_scaledKernel (fun w ↦ f w b c),
      integral_dilate_mul_scaledKernel (fun w ↦ f w b c)]
  have hinj : Set.InjOn (fun k : ℤ ↦ r - k) (I : Set ℤ) := fun a _ b _ h ↦ by
    simpa only [sub_right_inj] using h
  have himg : ∑ k ∈ I, (3 : ℝ) ^ (γ * ((k : ℝ) - r)) * (T (J + 1 - (r - k)) - T (1 - (r - k))) =
      ∑ s ∈ I.image (fun k ↦ r - k), (3 : ℝ) ^ (-(γ * s)) * (T (J + 1 - s) - T (1 - s)) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show γ * ((k : ℝ) - r) = -(γ * ((r - k : ℤ) : ℝ)) by push_cast; ring]
  have hmain := abs_sum_shells_sub_le (T := T) (P := ∫ w, f w b c * dipoleKernel i b w)
    (B := K * B) (γ := γ) (r₀ := r₀) (m := m) (J := J) (L := L) (by positivity) hγ hJ hL hP
    (fun n hn ↦ (hlow n hn).trans (mul_le_mul_of_nonneg_right hCB (by positivity)))
    (fun n ↦ (hstep n).trans hCB) (S := I.image fun k ↦ r - k)
    (fun s hs ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hs
      have := Finset.mem_Ioc.1 (hI hk)
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    (fun s hs ↦ by
      have := Finset.mem_Icc.1 hs
      exact Finset.mem_image.2 ⟨r - s, hI' (Finset.mem_Icc.2 ⟨by omega, by omega⟩), by omega⟩)
  rw [hsum, himg]
  refine hmain.trans ?_
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hE : 0 ≤ γ * J * L * (L + J) := by positivity
  have h1 : (L : ℝ) + (m + 1) * J ^ 2 + γ * J * L * (L + J) ≤
      (m + 1) * (L + J ^ 2 + γ * J * L * (L + J)) := by
    linarith only [mul_nonneg hm hL0, mul_nonneg hm hE]
  calc _ ≤ 6 * (K * B) * ((m + 1) * (L + J ^ 2 + γ * J * L * (L + J))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

end QuenchedIntermittency.ShellQuadrupole
