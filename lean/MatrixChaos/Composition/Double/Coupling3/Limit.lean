module

public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.frobNorm
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! # Passing a Frobenius `L²` bound to the limit

If `J n → A` and `E n → N` in `L²(P)` entrywise, the entries of `J n` and `E n` and `∫ |J n - E n|_F² ≤ B` for large `n`, then `|A - N|_F²` is integrable with integral `≤ B`: the
entries of `A - N` are the `L²` limits of those of `J n - E n`, and `∫ f² = ‖f‖_{L²}²`.
-/

public section

open MeasureTheory Filter Topology Matrix

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem coupleLim_integral_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, f ω ^ 2 ∂P = (eLpNorm f 2 P).toReal ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp),
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, ← Real.rpow_natCast]
  rw [← Real.rpow_mul (by positivity)]
  norm_num

private theorem coupleLim_frob {F : Ω → Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ i j, MemLp (fun ω => F ω i j) 2 P) :
    Integrable (fun ω => frobNorm (F ω) ^ 2) P ∧ ∫ ω, frobNorm (F ω) ^ 2 ∂P =
      ∑ i, ∑ j, (eLpNorm (fun ω => F ω i j) 2 P).toReal ^ 2 := by
  simp only [frobNorm_sq_eq_sum_entries]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).integrable_sq,
    ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).integrable_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (h i j).integrable_sq]
  exact Finset.sum_congr rfl fun j _ => coupleLim_integral_sq (h i j)

private theorem coupleLim_abs_sub {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |(eLpNorm f 2 P).toReal - (eLpNorm g 2 P).toReal| ≤ (eLpNorm (f - g) 2 P).toReal := by
  have := abs_norm_sub_norm_le (hf.toLp f) (hg.toLp g)
  rwa [← MemLp.toLp_sub, Lp.norm_toLp, Lp.norm_toLp, Lp.norm_toLp] at this

/-- **Limit of a Frobenius bound**: see the module docstring. -/
theorem integral_frobNorm_sub_le_of_tendstoInL2 {J E : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {A N : Ω → Matrix (Fin d) (Fin d) ℝ} (hJ : TendstoInL2 P J atTop A)
    (hE : TendstoInL2 P E atTop N) {B : ℝ}
    (hb : ∀ᶠ n in atTop, ∫ ω, frobNorm (J n ω - E n ω) ^ 2 ∂P ≤ B) :
    Integrable (fun ω => frobNorm (A ω - N ω) ^ 2) P ∧
      ∫ ω, frobNorm (A ω - N ω) ^ 2 ∂P ≤ B := by
  have hF i j : MemLp (fun ω => (A ω - N ω) i j) 2 P := (hJ.1 i j).sub (hE.1 i j)
  -- the entries `J n - A`, `E n - N` are eventually in `L²`
  have hfin (M : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ) (L : Ω → Matrix (Fin d) (Fin d) ℝ)
      (hL : TendstoInL2 P M atTop L) :
      ∀ᶠ n in atTop, ∀ i j, MemLp (fun ω => M n ω i j - L ω i j) 2 P := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro j
    filter_upwards [(hL.2 i j).eventually (gt_mem_nhds ENNReal.zero_lt_top)] with n hn using hn
  obtain ⟨hint, hval⟩ := coupleLim_frob hF
  have hfn : ∀ᶠ n in atTop, ∀ i j, MemLp (fun ω => J n ω i j - E n ω i j) 2 P := by
    filter_upwards [hfin J A hJ, hfin E N hE] with n h1 h2 i j
    have := ((h1 i j).sub (h2 i j)).add (hF i j)
    convert this using 1
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.sub_apply]
    ring
  refine ⟨hint, hval ▸ ?_⟩
  have hlim : Tendsto (fun n => ∑ i, ∑ j,
      (eLpNorm (fun ω => J n ω i j - E n ω i j) 2 P).toReal ^ 2) atTop
      (𝓝 (∑ i, ∑ j, (eLpNorm (fun ω => (A ω - N ω) i j) 2 P).toReal ^ 2)) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    refine Tendsto.pow ?_ 2
    have hd : Tendsto (fun n => (eLpNorm ((fun ω => J n ω i j - A ω i j) -
        (fun ω => E n ω i j - N ω i j)) 2 P).toReal) atTop (𝓝 0) := by
      have h0 := (hJ.2 i j).add (hE.2 i j)
      rw [add_zero] at h0
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
          fun n => eLpNorm_sub_le (by norm_num))
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      ?_ hd)
    filter_upwards [hfn] with n h1
    have e : (fun ω => J n ω i j - E n ω i j) - (fun ω => (A ω - N ω) i j) =
        (fun ω => J n ω i j - A ω i j) - (fun ω => E n ω i j - N ω i j) := by
      funext ω; simp only [Pi.sub_apply, Matrix.sub_apply]; ring
    rw [Real.dist_eq, ← e]
    exact coupleLim_abs_sub (h1 i j) (hF i j)
  refine le_of_tendsto hlim ?_
  filter_upwards [hb, hfn] with n hn h1
  exact ((coupleLim_frob (F := fun ω => J n ω - E n ω) h1).2).symm.trans_le hn

end MatrixChaos
