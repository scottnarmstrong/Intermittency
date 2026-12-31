module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.Prelim.Compare.FaceGeometry
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Angular
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Campanato
import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Homogeneous

/-! # The response to stacked shells

Step D3 of `sections/13-bshells.tex`, (e.bsD.resp) (lines 206–214). The stacked field is
`F̃(y) = ∑_{k ∈ I} 3^{γ(k-r)} f(3^{r-k} y)`. If `f` is bounded by `B` and vanishes off `□_L ∖ □_{r₀}`, at most
`L` summands are nonzero at each point, so that `|F̃| ≤ B L`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.ShellQuadrupole

variable {d : ℕ}

/-- `F̃(y) = ∑_{k ∈ I} 3^{γ(k-r)} f(3^{r-k} y)`. -/
@[expose] noncomputable def stackedField (f : Vec d → Mat d) (γ : ℝ) (r : ℤ) (I : Finset ℤ)
    (y : Vec d) : Mat d :=
  ∑ k ∈ I, (3 : ℝ) ^ (γ * ((k : ℝ) - r)) • f ((3 : ℝ) ^ (r - k) • y)

theorem stackedField_apply (f : Vec d → Mat d) (γ : ℝ) (r : ℤ) (I : Finset ℤ) (y : Vec d)
    (a b : Fin d) : stackedField f γ r I y a b =
      ∑ k ∈ I, (3 : ℝ) ^ (γ * ((k : ℝ) - r)) * f ((3 : ℝ) ^ (r - k) • y) a b := by
  rw [stackedField, Matrix.sum_apply]
  rfl

theorem continuous_stackedField {f : Vec d → Mat d} (hf : ∀ a b, Continuous fun x ↦ f x a b)
    (γ : ℝ) (r : ℤ) (I : Finset ℤ) (a b : Fin d) :
    Continuous fun y ↦ stackedField f γ r I y a b := by
  simp only [stackedField_apply]
  exact continuous_finsetSum _ fun k _ ↦
    continuous_const.mul ((hf a b).comp (continuous_const_smul _))

/-- A point of the shell `□_L ∖ □_{r₀}` in terms of the maximum norm. -/
theorem norm_of_mem_shell {w : Vec d} {r₀ L : ℕ}
    (h : w ∈ cube (0 : Vec d) L \ cube (0 : Vec d) r₀) :
    (3 : ℝ) ^ r₀ / 2 ≤ ‖w‖ ∧ ‖w‖ < (3 : ℝ) ^ L / 2 := by
  obtain ⟨h1, h2⟩ := h
  rw [compare_mem_cube] at h1 h2
  simp only [Pi.zero_apply, sub_zero, zpow_natCast] at h1 h2
  refine ⟨?_, (pi_norm_lt_iff (by positivity)).2 h1⟩
  by_contra h3
  exact h2 ((pi_norm_lt_iff (by positivity)).1 (not_le.1 h3))

/-- At each point at most `L` shells are nonzero. -/
private theorem card_active_le {y : Vec d} {r : ℤ} {r₀ L : ℕ} (T : Finset ℤ)
    (hT : ∀ k ∈ T, (3 : ℝ) ^ r₀ / 2 ≤ ‖(3 : ℝ) ^ (r - k) • y‖ ∧
      ‖(3 : ℝ) ^ (r - k) • y‖ < (3 : ℝ) ^ L / 2) : T.card ≤ L := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  set m := T.max' hne
  have hm := (hT m (T.max'_mem hne)).1
  have hsub : T ⊆ Finset.Ioc (m - L) m := fun k hk ↦ by
    refine Finset.mem_Ioc.2 ⟨?_, T.le_max' k hk⟩
    have h := (hT k hk).2
    have h3 (n : ℤ) : (0 : ℝ) < 3 ^ n := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (h3 _)] at h hm
    have h1 : (3 : ℝ) ^ (m - k) * (3 : ℝ) ^ (r - m) = (3 : ℝ) ^ (r - k) := by
      rw [← zpow_add₀ three_ne_zero]
      congr 1
      ring
    have h2 : (3 : ℝ) ^ (m - k) < (3 : ℝ) ^ (L : ℤ) := by
      have h4 : (1 : ℝ) ≤ 3 ^ r₀ := one_le_pow₀ (by norm_num)
      have h5 := mul_le_mul_of_nonneg_left hm (h3 (m - k)).le
      rw [← mul_assoc, h1] at h5
      have h6 := le_mul_of_one_le_right (h3 (m - k)).le h4
      rw [zpow_natCast]
      linarith only [h, h5, h6]
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 h2
    omega
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [Int.card_Ioc]
  omega

/-- `|F̃| ≤ B L`. -/
theorem abs_stackedField_le {f : Vec d → Mat d} {B γ : ℝ} {r₀ L : ℕ} {r : ℤ} {I : Finset ℤ}
    (hB : ∀ x a b, |f x a b| ≤ B) (hγ : 0 ≤ γ)
    (hs : ∀ x, f x ≠ 0 → x ∈ cube (0 : Vec d) L \ cube (0 : Vec d) r₀)
    (hI : ∀ k ∈ I, k ≤ r) (y : Vec d) (a b : Fin d) : |stackedField f γ r I y a b| ≤ B * L := by
  classical
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 a b)
  rw [stackedField_apply]
  set T := I.filter fun k ↦ f ((3 : ℝ) ^ (r - k) • y) ≠ 0 with hT
  have hcard : T.card ≤ L := card_active_le T fun k hk ↦
    norm_of_mem_shell (hs _ (Finset.mem_filter.1 hk).2)
  have hsum : ∑ k ∈ I, (3 : ℝ) ^ (γ * ((k : ℝ) - r)) * f ((3 : ℝ) ^ (r - k) • y) a b =
      ∑ k ∈ T, (3 : ℝ) ^ (γ * ((k : ℝ) - r)) * f ((3 : ℝ) ^ (r - k) • y) a b := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k hk hkT ↦ ?_).symm
    have h0 : f ((3 : ℝ) ^ (r - k) • y) = 0 := by
      by_contra h
      exact hkT (Finset.mem_filter.2 ⟨hk, h⟩)
    rw [h0, Matrix.zero_apply, mul_zero]
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ B
    fun k hk ↦ ?_).trans ?_)
  · have hk' : (k : ℝ) ≤ r := by exact_mod_cast hI k (Finset.mem_filter.1 hk).1
    rw [abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonneg_of_nonpos hγ (by linarith only [hk'])))).trans (hB _ a b)
  · rw [nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hB0

theorem vecNorm_le_of_abs_le {v : Vec d} {K : ℝ} (hv : ∀ a, |v a| ≤ K) : vecNorm v ≤ d * K := by
  have h : vecNorm v ≤ ∑ a, |v a| := by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [vecNorm_sq_eq_vecNormSq, vecNormSq, vecDot]
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans_le
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun a ↦ |v a|)
        fun _ _ ↦ abs_nonneg _)
    rw [sq_abs, sq]
  refine h.trans ((Finset.sum_le_card_nsmul _ _ K fun a _ ↦ hv a).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The forcing `F̃ξ` is bounded by `d² B L |ξ|`. -/
theorem vecNorm_stackedForcing_le {f : Vec d → Mat d} {B γ : ℝ} {r₀ L : ℕ} {r : ℤ} {I : Finset ℤ}
    (hB : ∀ x a b, |f x a b| ≤ B) (hγ : 0 ≤ γ)
    (hs : ∀ x, f x ≠ 0 → x ∈ cube (0 : Vec d) L \ cube (0 : Vec d) r₀)
    (hI : ∀ k ∈ I, k ≤ r) (ξ y : Vec d) :
    vecNorm (matVecMul (stackedField f γ r I y) ξ) ≤ (d : ℝ) ^ 2 * (B * L * vecNorm ξ) := by
  rw [sq, mul_assoc]
  refine vecNorm_le_of_abs_le fun a ↦ ?_
  change |∑ b, stackedField f γ r I y a b * ξ b| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (B * L * vecNorm ξ) fun b _ ↦ ?_).trans_eq ?_)
  · rw [abs_mul]
    have h := abs_stackedField_le hB hγ hs hI y a b
    exact mul_le_mul h (abs_apply_le_vecNorm ξ b) (abs_nonneg _) ((abs_nonneg _).trans h)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem continuous_stackedForcing {f : Vec d → Mat d} (hf : ∀ a b, Continuous fun x ↦ f x a b)
    (γ : ℝ) (r : ℤ) (I : Finset ℤ) (ξ : Vec d) :
    Continuous fun y ↦ matVecMul (stackedField f γ r I y) ξ :=
  continuous_pi fun a ↦ continuous_finsetSum _ fun b _ ↦
    (continuous_stackedField hf γ r I a b).mul continuous_const

theorem memVectorL2_stackedForcing [NeZero d] {f : Vec d → Mat d}
    (hf : ∀ a b, Continuous fun x ↦ f x a b) (γ : ℝ) (r : ℤ) (I : Finset ℤ) (ξ : Vec d) :
    MemVectorL2 (cube (0 : Vec d) 0) fun y ↦ matVecMul (stackedField f γ r I y) ξ :=
  memLp_two_cube (continuous_stackedForcing hf γ r I ξ) 0

/-- **(e.bsD.resp)** for a bounded matrix field supported in the shell `□_L ∖ □_{r₀}`. -/
theorem exists_stacked_response (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → Mat d) (B γ : ℝ) (r₀ L J : ℕ) (r : ℤ) (I : Finset ℤ),
      (∀ a b, Continuous fun x ↦ f x a b) → (∀ x a b, |f x a b| ≤ B) →
      (∀ x, f x ≠ 0 → x ∈ cube (0 : Vec d) L \ cube (0 : Vec d) r₀) →
      0 ≤ γ → 2 ≤ J → (∀ k ∈ I, k ≤ r) →
      ∀ (ξ : Vec d) (ψ : H10Function (cube (0 : Vec d) 0)),
      IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube (0 : Vec d) 0) ψ.toH1Function
        (fun y ↦ matVecMul (stackedField f γ r I y) ξ) →
      cubeOscillation (cube (0 : Vec d) 0) 0 ψ.toH1Function.toFun +
          affineExcessScaled (-(J : ℤ) + 2) (cube (0 : Vec d) (-(J : ℤ) + 2))
            ψ.toH1Function.toFun ≤ C * B * L * vecNorm ξ ∧
      ∀ hψ : MemLp ψ.toH1Function.toFun 2 (volume.restrict (cube (0 : Vec d) (-(J : ℤ)))),
        vecNorm (affineSlope (cube (0 : Vec d) (-(J : ℤ)))
          (isBox_cube (0 : Vec d) (-(J : ℤ))).affineDomain (hψ.toLp _)) ≤
            C * B * J * L * vecNorm ξ := by
  obtain ⟨C, hC, h⟩ := exists_bounded_response d
  have hd : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  refine ⟨2 * C * d ^ 2, by positivity, ?_⟩
  intro f B γ r₀ L J r I hf hB hs hγ hJ hI ξ ψ hψ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 0)
  have hX : 0 ≤ B * L * vecNorm ξ :=
    mul_nonneg (mul_nonneg hB0 (Nat.cast_nonneg _)) (vecNorm_nonneg ξ)
  obtain ⟨-, h1, h2, h3⟩ := h _ ((d : ℝ) ^ 2 * (B * L * vecNorm ξ)) (by positivity)
    (memVectorL2_stackedForcing hf γ r I ξ) (vecNorm_stackedForcing_le hB hγ hs hI ξ) ψ hψ
  refine ⟨?_, fun hψL ↦ (h3 J hψL).trans ?_⟩
  · have h4 := h2 (J - 2)
    rw [show -((J - 2 : ℕ) : ℤ) = -(J : ℤ) + 2 by omega] at h4
    exact (add_le_add h1 h4).trans_eq (by ring)
  · have hJ1 : (1 : ℝ) + J ≤ 2 * J := by
      have : (2 : ℝ) ≤ J := by exact_mod_cast hJ
      linarith only [this]
    calc _ ≤ C * (2 * J) * ((d : ℝ) ^ 2 * (B * L * vecNorm ξ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ1 hC.le) (by positivity)
      _ = _ := by ring

end QuenchedIntermittency.ShellQuadrupole
