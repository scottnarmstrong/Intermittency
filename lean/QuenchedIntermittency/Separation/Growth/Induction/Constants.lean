module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Choice of the observation and gap scales

The order `r₀, L, J, D, Kmin, γK` and the error budget of Proposition 10.3,
Step 4 (`08-separation.tex:115–117`).
-/

public section

open Filter
open scoped Topology

namespace QuenchedIntermittency.Separation

private theorem qigrowB_decay {s : ℝ} (hs : 0 < s) (a : ℝ) :
    Tendsto (fun n : ℤ ↦ (3 : ℝ) ^ (-s * ((n : ℝ) - a))) atTop (𝓝 0) := by
  have hc : Tendsto (fun n : ℤ ↦ (n : ℝ) - a) atTop atTop :=
    by simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-a) tendsto_intCast_atTop_atTop
  exact (tendsto_rpow_atBot_of_base_gt_one 3 (by norm_num)).comp
    (hc.const_mul_atTop_of_neg (neg_neg_of_pos hs))

/-- The losses in Step 4 can be made small in the order of the paper. Any
earlier smallness threshold for disorder can be retained as `γbar`.
`Cabs` denotes the absorption coefficient (C_1C'_1). -/
theorem qigrowB_choose_scales (d : ℕ) (hd : 2 ≤ d) (rstar : ℕ) (k : ℕ)
    (C₀ Cb ε Q : ℝ) (_hC₀ : 1 ≤ C₀) (_hCb : 1 ≤ Cb) (hε : 0 < ε) (hQ : 0 < Q) :
    ∃ r₀ : ℤ, (rstar : ℤ) ≤ r₀ ∧ Cb * (3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) ≤ ε / 10 ∧
    let A₀ := r₀ + 2 + ⌈Real.logb 3 (20 + 20 * Real.sqrt (d : ℝ))⌉
    ∀ Cnear : ℝ, 0 ≤ Cnear →
    ∃ L : ℤ, A₀ + 3 < L ∧
      Cb * (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) ≤ ε / 10 ∧
      Cnear * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((L : ℝ) - A₀)) ≤ ε / 10 ∧
    ∃ J : ℤ, 2 ≤ J ∧
      Cb * ((1 + (J : ℝ)) * (3 : ℝ) ^ (-(J : ℝ)) + (3 : ℝ) ^ (-(J : ℝ) / 2)) ≤ ε / 10 ∧
    ∀ Cabs CJ : ℝ, 0 ≤ Cabs → 0 < CJ →
    ∃ D : ℤ, 0 < D ∧ L + J + A₀ + 10 < D ∧
      Cabs * (3 : ℝ) ^ (-(1 / 64 : ℝ) * (D : ℝ)) ≤ 1 / 4 ∧
      (k : ℤ) ≤ D - L - J - 2 ∧
      C₀ * (3 : ℝ) ^ (-(((D - L - J - 2 : ℤ) : ℝ) / 4)) ≤ 1 / 4 ∧
      CJ * ((3 : ℝ) ^ (-(1 / 64 : ℝ) * (D : ℝ)) + (3 : ℝ) ^ (-(D : ℝ) / 2)) ≤ ε / 10 ∧
    ∀ CD : ℝ, 0 < CD →
    ∃ Kmin : ℝ, 1 ≤ Kmin ∧ CD ≤ Kmin ∧ CD / Kmin ≤ ε / 10 ∧
    ∀ K ≥ Kmin, ∀ γbar : ℝ, 0 < γbar →
    ∃ γK : ℝ, 0 < γK ∧ γK ≤ γbar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γK →
      let X := K * Real.sqrt γ
      X ≤ 1 / 10 ∧ Q * X ≤ 1 ∧ CJ * X ≤ ε / 10 ∧
      let ϖ := (3 : ℝ) ^ (-((d : ℝ) * r₀ / 2)) +
        (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)) +
        (1 + (J : ℝ)) * (3 : ℝ) ^ (-(J : ℝ))
      Cb * (ϖ + (3 : ℝ) ^ (-(J : ℝ) / 2)) +
        Cnear * (3 : ℝ) ^ (-(1 / 64 : ℝ) * ((L : ℝ) - A₀)) +
        CJ * ((3 : ℝ) ^ (-(1 / 64 : ℝ) * (D : ℝ)) +
          (3 : ℝ) ^ (-(D : ℝ) / 2) + X) + CD / K ≤ ε := by
  have hε₁₀ : 0 < ε / 10 := by positivity
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hlimr : Tendsto (fun r : ℤ ↦ Cb * (3 : ℝ) ^ (-((d : ℝ) * r / 2))) atTop (𝓝 0) := by
    have h := (qigrowB_decay (by positivity : 0 < (d : ℝ) / 2) 0).const_mul Cb
    rw [mul_zero] at h
    refine h.congr fun r ↦ ?_
    congr 2
    ring
  obtain ⟨r₀, hr, hr₀⟩ := ((eventually_ge_atTop (rstar : ℤ)).and
    (hlimr.eventually (gt_mem_nhds hε₁₀))).exists
  refine ⟨r₀, hr, hr₀.le, ?_⟩
  intro A₀ Cnear _
  have hlimL : Tendsto (fun L : ℤ ↦ Cb * (3 : ℝ) ^ (-((d : ℝ) * ((L : ℝ) - r₀ - 2) / 2)))
      atTop (𝓝 0) := by
    have h := (qigrowB_decay (by positivity : 0 < (d : ℝ) / 2) ((r₀ : ℝ) + 2)).const_mul Cb
    rw [mul_zero] at h
    refine h.congr fun L ↦ ?_
    congr 2
    ring
  have hnear := (qigrowB_decay (by norm_num : (0 : ℝ) < 1 / 64) A₀).const_mul Cnear
  rw [mul_zero] at hnear
  obtain ⟨L, hL, hL₁, hL₂⟩ := ((eventually_gt_atTop (A₀ + 3)).and
    ((hlimL.eventually (gt_mem_nhds hε₁₀)).and (hnear.eventually (gt_mem_nhds hε₁₀)))).exists
  refine ⟨L, hL, hL₁.le, hL₂.le, ?_⟩
  have hJ₁ : Tendsto (fun J : ℤ ↦ (3 : ℝ) ^ (-(J : ℝ))) atTop (𝓝 0) := by
    simpa only [neg_one_mul, sub_zero] using qigrowB_decay one_pos 0
  have hJ₂ : Tendsto (fun J : ℤ ↦ (3 : ℝ) ^ (-(J : ℝ) / 2)) atTop (𝓝 0) := by
    refine (qigrowB_decay (by norm_num : (0 : ℝ) < 1 / 2) 0).congr fun J ↦ ?_
    congr 1
    ring
  have hJ₃ : Tendsto (fun J : ℤ ↦ (J : ℝ) * (3 : ℝ) ^ (-(J : ℝ))) atTop (𝓝 0) := by
    refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.log 3)
      (Real.log_pos (by norm_num))).comp tendsto_intCast_atTop_atTop).congr fun J ↦ ?_
    simp only [Function.comp_apply, Real.rpow_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 2
    ring
  have hJs : Tendsto (fun J : ℤ ↦ Cb * ((1 + (J : ℝ)) * (3 : ℝ) ^ (-(J : ℝ)) +
      (3 : ℝ) ^ (-(J : ℝ) / 2))) atTop (𝓝 0) := by
    have h := ((hJ₁.add hJ₃).add hJ₂).const_mul Cb
    simpa only [add_mul, one_mul, add_zero, mul_zero] using h
  obtain ⟨J, hJ, hJsmall⟩ := ((eventually_ge_atTop (2 : ℤ)).and
    (hJs.eventually (gt_mem_nhds hε₁₀))).exists
  refine ⟨J, hJ, hJsmall.le, ?_⟩
  intro Cabs CJ _ hCJ
  have htD : Tendsto (fun D : ℤ ↦ (3 : ℝ) ^ (-(1 / 64 : ℝ) * (D : ℝ))) atTop (𝓝 0) := by
    simpa only [sub_zero] using qigrowB_decay (by norm_num : (0 : ℝ) < 1 / 64) 0
  have habs := htD.const_mul Cabs
  rw [mul_zero] at habs
  have hDs := (htD.add hJ₂).const_mul CJ
  rw [add_zero, mul_zero] at hDs
  have hg : Tendsto (fun D : ℤ ↦ C₀ * (3 : ℝ) ^ (-(((D - L - J - 2 : ℤ) : ℝ) / 4)))
      atTop (𝓝 0) := by
    have h := (qigrowB_decay (by norm_num : (0 : ℝ) < 1 / 4) ((L : ℝ) + J + 2)).const_mul C₀
    rw [mul_zero] at h
    refine h.congr fun D ↦ ?_
    congr 2
    push_cast
    ring
  obtain ⟨D, hD₁, hD₂, hD₃, hD₄, hD₅, hD₆⟩ :=
    ((eventually_gt_atTop (0 : ℤ)).and ((eventually_gt_atTop (L + J + A₀ + 10)).and
    ((habs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
    ((eventually_ge_atTop (L + J + 2 + (k : ℤ))).and
    ((hg.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
      (hDs.eventually (gt_mem_nhds hε₁₀))))))).exists
  refine ⟨D, hD₁, hD₂, hD₃.le, by omega, hD₅.le, hD₆.le, ?_⟩
  intro CD hCD
  let Kmin := max 1 (max CD (CD / (ε / 10)))
  have hKm : 1 ≤ Kmin := le_max_left ..
  have hKm₀ : 0 < Kmin := one_pos.trans_le hKm
  have hratio : CD / Kmin ≤ ε / 10 := by
    apply (div_le_iff₀ hKm₀).2
    exact ((div_le_iff₀ hε₁₀).mp
      ((le_max_right CD _).trans (le_max_right 1 _))).trans_eq (mul_comm ..)
  refine ⟨Kmin, hKm, (le_max_left CD _).trans (le_max_right 1 _), hratio, ?_⟩
  intro K hK γbar hγbar
  have hK₀ := hKm₀.trans_le hK
  let x := min (1 / 10 : ℝ) (min Q⁻¹ ((ε / 10) / CJ))
  have hx : 0 < x := lt_min (by norm_num) (lt_min (inv_pos.mpr hQ) (div_pos hε₁₀ hCJ))
  refine ⟨min γbar ((x / K) ^ 2), lt_min hγbar (by positivity), min_le_left .., ?_⟩
  intro γ _ hγ X
  have hsmall := Real.sqrt_le_sqrt (hγ.trans (min_le_right ..))
  rw [Real.sqrt_sq (div_nonneg hx.le hK₀.le)] at hsmall
  have hX : X ≤ x := (mul_le_mul_of_nonneg_left hsmall hK₀.le).trans_eq (mul_div_cancel₀ _ hK₀.ne')
  have hQX := mul_le_mul_of_nonneg_left
    (hX.trans ((min_le_right ..).trans (min_le_left ..) : x ≤ Q⁻¹)) hQ.le
  rw [mul_inv_cancel₀ hQ.ne'] at hQX
  have hJX := (le_div_iff₀ hCJ).mp
    (hX.trans ((min_le_right ..).trans (min_le_right ..) : x ≤ (ε / 10) / CJ))
  have hDK := (div_le_div_of_nonneg_left hCD.le hKm₀ hK).trans hratio
  refine ⟨hX.trans (min_le_left ..), hQX, by rwa [mul_comm], ?_⟩
  intro ϖ
  dsimp only [ϖ]
  nlinarith only [hr₀, hL₁, hL₂, hJsmall, hD₆, hJX, hDK, hε]

end QuenchedIntermittency.Separation
