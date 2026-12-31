module

public import IntermittentField.Propagation.Semigroup.Basic
public import AnomalousScaling.Frozen.Defs.matInner
import IntermittentField.Propagation.Step.Step3
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # The weighted norm of a compactly supported test function (Theorem 4.4(1), `04:143`–`04:145`)

If `g ∈ C⁴` vanishes outside `{|𝐔|_F ≤ M₀}` (`M₀ ≥ 1`) and `|D^l g(𝐔)[v]| ≤ B ∏ |v_i|_F` for `l ≤ 4`, then
`‖g‖_* ≤ 16 M₀⁴ B` (and `B ≥ 0`).
-/

public section

open Homogenization Filter Topology
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d r : ℕ}

private theorem pgone_frob (V : Fin 1 → Fin r → Mat d) :
    pgsemiFrob V = Real.sqrt (∑ j, matInner (V 0 j) (V 0 j)) := by
  simp [pgsemiFrob, pgstep_matInner_self]

private theorem pgone_cont :
    Continuous fun U : Fin r → Mat d ↦ Real.sqrt (∑ j, matInner (U j) (U j)) := by
  have hc : Continuous fun A : Mat d ↦ MatrixChaos.frobNorm A := by
    simpa only [Real.rpow_one] using MatrixChaos.continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one
  simp only [pgstep_matInner_self]
  fun_prop

/-- **Weighted norm of a compactly supported function** (`04:143`–`04:145`):
`‖g(W 0)‖_* ≤ 16 M₀⁴ B`, with `B ≥ 0`. -/
theorem pgone_norm_le {g : (Fin r → Mat d) → ℝ} {M₀ B : ℝ} (hg : ContDiff ℝ 4 g) (hM₀ : 1 ≤ M₀)
    (hsupp : ∀ U, M₀ < Real.sqrt (∑ j, matInner (U j) (U j)) → g U = 0)
    (hB : ∀ l : ℕ, l ≤ 4 → ∀ U (v : Fin l → Fin r → Mat d), |iteratedFDeriv ℝ l g U v| ≤
        B * ∏ i, Real.sqrt (∑ j, matInner (v i j) (v i j))) :
    0 ≤ B ∧ pgsemiNorm (fun W : Fin 1 → Fin r → Mat d ↦ g (W 0)) ≤ ENNReal.ofReal (16 * M₀ ^ 4 * B) := by
  have hB0 : 0 ≤ B := by
    have := hB 0 (by norm_num) 0 (fun i ↦ Fin.elim0 i)
    simpa using (abs_nonneg _).trans this
  refine ⟨hB0, iSup_le fun l ↦ iSup_le fun V ↦ iSup_le fun h ↦ ENNReal.ofReal_le_ofReal ?_⟩
  have hl : (l : ℕ) ≤ 4 := Nat.lt_succ_iff.1 l.2
  have hM1 : 0 ≤ 16 * M₀ ^ 4 * B := by positivity
  let eval : (Fin 1 → Fin r → Mat d) →L[ℝ] (Fin r → Mat d) := ContinuousLinearMap.proj 0
  by_cases hV : M₀ < Real.sqrt (∑ j, matInner (V 0 j) (V 0 j))
  · have hev : (fun W : Fin 1 → Fin r → Mat d ↦ g (W 0)) =ᶠ[𝓝 V] fun _ ↦ 0 := by
      have : IsOpen {W : Fin 1 → Fin r → Mat d |
          M₀ < Real.sqrt (∑ j, matInner (W 0 j) (W 0 j))} :=
        isOpen_lt continuous_const (pgone_cont.comp eval.continuous)
      filter_upwards [this.mem_nhds hV] with W hW using hsupp _ hW
    have h0 := (Filter.EventuallyEq.iteratedFDeriv ℝ hev (l : ℕ)).eq_of_nhds
    rw [h0]
    simpa [iteratedFDeriv_fun_zero] using hM1
  · rw [not_lt] at hV
    have hcomp : iteratedFDeriv ℝ (l : ℕ) (fun W : Fin 1 → Fin r → Mat d ↦ g (W 0)) V h.1 =
        iteratedFDeriv ℝ (l : ℕ) g (V 0) (fun k ↦ h.1 k 0) := by
      have := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin (l : ℕ) ↦ Fin 1 → Fin r → Mat d) ℝ ↦ L h.1)
        (eval.iteratedFDeriv_comp_right hg V (i := (l : ℕ)) (by exact_mod_cast hl))
      exact this
    have hprod : ∏ k, Real.sqrt (∑ j, matInner (h.1 k 0 j) (h.1 k 0 j)) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ Real.sqrt_nonneg _) fun k _ ↦ by rw [← pgone_frob]; exact h.2 k
    have h1 : |iteratedFDeriv ℝ (l : ℕ) g (V 0) (fun k ↦ h.1 k 0)| ≤ B :=
      (hB _ hl _ _).trans (by simpa using mul_le_mul_of_nonneg_left hprod hB0)
    have h2 : (1 + pgsemiFrob V) ^ (l : ℕ) ≤ 16 * M₀ ^ 4 := by
      rw [pgone_frob]
      calc (1 + Real.sqrt (∑ j, matInner (V 0 j) (V 0 j))) ^ (l : ℕ) ≤ (2 * M₀) ^ (l : ℕ) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ (2 * M₀) ^ 4 := pow_le_pow_right₀ (by linarith) hl
        _ = 16 * M₀ ^ 4 := by ring
    rw [hcomp]
    calc _ ≤ (16 * M₀ ^ 4) * B :=
          mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
      _ = _ := rfl

end IntermittentField
