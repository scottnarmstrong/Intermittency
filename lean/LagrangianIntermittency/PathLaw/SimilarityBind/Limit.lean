module

public import LagrangianIntermittency.PathLaw.SimilarityBind.Window
public import SpontaneousStochasticity.Brown.Path
import LagrangianIntermittency.Frozen.windowOf_apply
import LagrangianIntermittency.Laws.Joint.Window

/-!
# The limit of the rescaled martingale and dissipation windows (`11-law.tex:85`)

`(M̃, Ã) → (√2 |v| β, (2s|v|²)_s)` where `v = F_λξ` and `β` is a standard real Brownian motion
independent of `F_λ`: the law of the limit and the values of the maps of Corollary 3.20 on it.
-/

public section

open MeasureTheory MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathLaw

/-- The window on `[0, t₁]` of `√2 N β`. -/
@[expose] noncomputable def llsim_limM (t₁ N : ℝ) (b : ContinuousPath ℝ) :
    C(Set.Icc (0 : ℝ) t₁, ℝ) :=
  windowOf 0 t₁ 1 fun t ↦ Real.sqrt 2 * N * b t

/-- The window on `[0, t₁]` of `(2tN²)_t`. -/
@[expose] noncomputable def llsim_limA (t₁ N : ℝ) : C(Set.Icc (0 : ℝ) t₁, ℝ) :=
  windowOf 0 t₁ 1 fun t ↦ 2 * (t : ℝ) * N ^ 2

private theorem llsim_continuous_time (a b τ : ℝ) :
    Continuous fun s : Set.Icc a b ↦ ((s : ℝ) * τ).toNNReal :=
  continuous_real_toNNReal.comp (continuous_subtype_val.mul continuous_const)

theorem llsim_limM_apply (t₁ N : ℝ) (b : ContinuousPath ℝ) (s : Set.Icc (0 : ℝ) t₁) :
    llsim_limM t₁ N b s = Real.sqrt 2 * N * b (s : ℝ).toNNReal := by
  rw [llsim_limM, windowOf_apply (f := fun t ↦ Real.sqrt 2 * N * b t)
    (continuous_const.mul ((map_continuous b).comp (llsim_continuous_time 0 t₁ 1))), mul_one]

theorem llsim_limA_apply (t₁ N : ℝ) (s : Set.Icc (0 : ℝ) t₁) :
    llsim_limA t₁ N s = 2 * (s : ℝ) * N ^ 2 := by
  rw [llsim_limA, windowOf_apply (f := fun t : ℝ≥0 ↦ 2 * (t : ℝ) * N ^ 2)
    ((continuous_const.mul (NNReal.continuous_coe.comp
      (llsim_continuous_time 0 t₁ 1))).mul continuous_const), mul_one,
    Real.coe_toNNReal _ s.2.1]

/-- The limit pair is measurable in a random `N` and the Brownian path. -/
theorem llsim_measurable_lim {Ω : Type*} [MeasurableSpace Ω] {N : Ω → ℝ} (hN : Measurable N)
    (t₁ : ℝ) :
    Measurable fun q : Ω × ContinuousPath ℝ ↦
      (llsim_limM t₁ (N q.1) q.2, llsim_limA t₁ (N q.1)) := by
  refine Measurable.prodMk ?_ ?_
  · refine Laws.lljoint_measurable_windowOf
      (f := fun (q : Ω × ContinuousPath ℝ) t ↦ Real.sqrt 2 * N q.1 * q.2 t)
      (fun t ↦ ?_) fun q ↦ ?_
    · exact (measurable_const.mul (hN.comp measurable_fst)).mul
        ((ContinuousMap.measurable_eval t).comp measurable_snd)
    · exact continuous_const.mul ((map_continuous q.2).comp (llsim_continuous_time 0 t₁ 1))
  · refine Laws.lljoint_measurable_windowOf
      (f := fun (q : Ω × ContinuousPath ℝ) (t : ℝ≥0) ↦ 2 * (t : ℝ) * N q.1 ^ 2)
      (fun t ↦ ?_) fun q ↦ ?_
    · exact measurable_const.mul ((hN.comp measurable_fst).pow_const 2)
    · exact (continuous_const.mul (NNReal.continuous_coe.comp
        (llsim_continuous_time 0 t₁ 1))).mul continuous_const

/-- The value of `(f, g) ↦ (f/√g, c g(s)/(2s))` at the limit is `((β_s/√s)_s, c N²)`. -/
theorem llsim_map_lim {ε t₀ N : ℝ} (hε : 0 < ε) (hN : 0 < N) (c : ℝ) (b : ContinuousPath ℝ) :
    (llsim_ratio ((llsim_limM t₀ N b).comp (llsim_incl hε.le),
          (llsim_limA t₀ N).comp (llsim_incl hε.le)),
        c • ((llsim_limA t₀ N).comp (llsim_incl hε.le) * llsim_weight hε)) =
      (windowOf ε t₀ 1 (fun t ↦ b t / Real.sqrt t), windowOf ε t₀ 1 (fun _ ↦ c * N ^ 2)) := by
  have hpos (s : Set.Icc ε t₀) : 0 < (s : ℝ) := hε.trans_le s.2.1
  have hcast (s : Set.Icc ε t₀) : ((((s : ℝ) * 1).toNNReal : ℝ≥0) : ℝ) = s := by
    rw [mul_one, Real.coe_toNNReal _ (hpos s).le]
  have hb : Continuous fun s : Set.Icc ε t₀ ↦
      b ((s : ℝ) * 1).toNNReal / Real.sqrt (((s : ℝ) * 1).toNNReal : ℝ) :=
    ((map_continuous b).comp (llsim_continuous_time ε t₀ 1)).div
      (NNReal.continuous_coe.comp (llsim_continuous_time ε t₀ 1)).sqrt fun s ↦ by
        change Real.sqrt ((((s : ℝ) * 1).toNNReal : ℝ≥0) : ℝ) ≠ 0
        rw [hcast]
        exact (Real.sqrt_pos.2 (hpos s)).ne'
  have hA (s : Set.Icc ε t₀) :
      (llsim_limA t₀ N).comp (llsim_incl hε.le) s = 2 * (s : ℝ) * N ^ 2 :=
    llsim_limA_apply t₀ N _
  refine Prod.ext (ContinuousMap.ext fun s ↦ ?_) (ContinuousMap.ext fun s ↦ ?_)
  · have ha (s : Set.Icc ε t₀) : 0 < (llsim_limA t₀ N).comp (llsim_incl hε.le) s := by
      rw [hA]
      exact mul_pos (mul_pos two_pos (hpos s)) (pow_pos hN 2)
    have hM : (llsim_limM t₀ N b).comp (llsim_incl hε.le) s =
        Real.sqrt 2 * N * b (s : ℝ).toNNReal := llsim_limM_apply t₀ N b _
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [llsim_ratio_apply ha, windowOf_apply (f := fun t : ℝ≥0 ↦ b t / Real.sqrt t) hb, hcast,
      hM, hA, mul_one, Real.sqrt_mul (mul_nonneg two_pos.le (hpos s).le),
      Real.sqrt_mul two_pos.le, Real.sqrt_sq hN.le]
    field_simp
  · change c * ((llsim_limA t₀ N).comp (llsim_incl hε.le) s * (2 * (s : ℝ))⁻¹) = _
    rw [windowOf_apply (f := fun _ : ℝ≥0 ↦ c * N ^ 2) continuous_const, hA]
    have := (hpos s).ne'
    field_simp

end LagrangianIntermittency.PathLaw
