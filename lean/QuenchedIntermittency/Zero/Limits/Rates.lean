module

public import QuenchedIntermittency.Common.Rates.LogRateMul

/-!
# Log rates with the prefactors of Steps 2 and 3 (`06-zero.tex:22-26`)

The prefactors `c (N+3)^{-E} 3^{sN}`, `N = k + 2`, have log rate `s`; `qizero_liminf_of_mul` is
`qicommon_liminf_logRate_ge_of_mul` for them.
-/

public section

open Filter Topology

namespace QuenchedIntermittency.Zero

/-- `log₃ (c (N+3)^{-E} 3^{s(k+2)}) / (k+2) → s` for `N = k + 2`. -/
theorem qizero_tendsto_logb_polyExp {c : ℝ} (hc : 0 < c) (E s : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.logb 3 (c * (((k + 2 : ℕ) : ℝ) + 3) ^ (-E) *
      (3 : ℝ) ^ (s * ((k : ℝ) + 2))) / ((k : ℝ) + 2)) atTop (𝓝 s) := by
  have hc' : 0 < c * (3 : ℝ) ^ (-2 * s) := mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _)
  have hg := (Common.qicommon_tendsto_logb_polyExp hc' (-E) s).comp (tendsto_add_atTop_nat 2)
  have hr : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 4) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ 2 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using (h1.const_add 1).congr fun k ↦ by field_simp; ring
  have := hg.mul hr
  rw [mul_one] at this
  refine this.congr fun k ↦ ?_
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  simp only [Function.comp_apply]
  push_cast
  have e : c * (3 : ℝ) ^ (-2 * s) * ((k : ℝ) + 2 + 3) ^ (-E) * (3 : ℝ) ^ (s * ((k : ℝ) + 2 + 2)) =
      c * ((k : ℝ) + 2 + 3) ^ (-E) * (3 : ℝ) ^ (s * ((k : ℝ) + 2)) := by
    have : (3 : ℝ) ^ (-2 * s) * (3 : ℝ) ^ (s * ((k : ℝ) + 2 + 2)) = (3 : ℝ) ^ (s * ((k : ℝ) + 2)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    calc _ = c * ((k : ℝ) + 2 + 3) ^ (-E) * ((3 : ℝ) ^ (-2 * s) * (3 : ℝ) ^ (s * ((k : ℝ) + 2 + 2))) := by ring
      _ = _ := by rw [this]
  rw [e]
  field_simp
  ring

/-- Lower rate with the prefactor `c (N+3)^{-E} 3^{s(k+2)}`, `N = k + 2`. -/
theorem qizero_liminf_of_mul {x y : ℕ → ENNReal} {a c E s : ℝ} (hc : 0 < c)
    (hxy : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (c * (((k + 2 : ℕ) : ℝ) + 3) ^ (-E) *
      (3 : ℝ) ^ (s * ((k : ℝ) + 2))) * y k ≤ x k)
    (hy : (a : EReal) ≤
      liminf (fun k : ℕ ↦ ENNReal.log (y k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop) :
    ((a + s : ℝ) : EReal) ≤
      liminf (fun k : ℕ ↦ ENNReal.log (x k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop :=
  Common.qicommon_liminf_logRate_ge_of_mul _ (qizero_tendsto_logb_polyExp hc E s)
    (Eventually.of_forall fun k ↦ by positivity) hxy hy

end QuenchedIntermittency.Zero
