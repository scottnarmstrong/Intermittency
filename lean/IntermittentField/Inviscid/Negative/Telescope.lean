module

public import IntermittentField.Inviscid.Negative.CellOps
public import IntermittentField.Inviscid.Negative.Projection
import SpontaneousStochasticity.Fractional.BesselNorm
import IntermittentField.Genealogy.Config.Cells
import AnomalousScaling.Model.Core.Facts

/-!
# Telescoping with the cell projections (Step 1 of the proof of Theorem 3.1(c))

`sections/07-inviscid.tex:160-162`. For `F, ψ ∈ L²(D)`, `n₀ ≤ 0`:
`∫_D (F - P_{n₀}F) ψ = lim_N ∫_D F (ψ - P_N ψ) + Σ_{N < n ≤ n₀} ∫_D P_{n-1}F (ψ - P_n ψ)`,
`P_n P_{n-1} = P_{n-1} P_n = P_n`, and the terms are bounded by the coarse bound on `P_{n-1}F` and the Gagliardo bound
on `ψ - P_n ψ`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open SpontaneousStochasticity.Fractional
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

local notation "Eucl" d => EuclideanSpace ℝ (Fin d)
local notation "D" => cube (0 : Vec d) 0

/-- The cell projection is measurable. -/
theorem ivneg_measurable_avg (n : ℤ) (g : Vec d → ℂ) : Measurable (ivneg_avg n g) :=
  (measurable_of_countable (fun z : Fin d → ℤ ↦ (((((3 : ℝ) ^ n) ^ d)⁻¹ : ℝ) • ∫ y in D ∩ {y | cellOf n y = z}, g y))).comp
    (gnsplit_measurable_cellOf n)

/-- The squared `L²(D)` norm, as a real number. -/
noncomputable def ivneg_sq (h : Vec d → ℂ) : ℝ := ∫ x in D, ‖h x‖ ^ 2

/-- `ivneg_sq` as the real part of the extended energy. -/
theorem ivneg_sq_eq {h : Vec d → ℂ} (hm : AEStronglyMeasurable h (volume.restrict D)) :
    ivneg_sq h = (∫⁻ x in D, ‖h x‖ₑ ^ 2).toReal := by
  unfold ivneg_sq
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x ↦ ‖h x‖ ^ 2) (ae_of_all _ fun _ ↦ by positivity)
    (hm.norm.pow 2)]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- A function with finite `L²(D)` energy is in `L²(D)`. -/
theorem ivneg_memLp_of_lintegral {h : Vec d → ℂ}
    (hm : AEStronglyMeasurable h (volume.restrict D)) (hf : ∫⁻ x in D, ‖h x‖ₑ ^ 2 ≠ ⊤) :
    MemLp h 2 (volume.restrict D) := by
  have h2 : eLpNorm h 2 (volume.restrict D) ≠ ⊤ := fun h0 ↦ hf (by
    rw [lintegral_enorm_sq_eq_eLpNorm_sq _ _ hm, h0]
    simp)
  exact lt_top_iff_ne_top.2 h2


/-- Cauchy–Schwarz on `D`. -/
theorem ivneg_cs {f g : Vec d → ℂ} (hf : MemLp f 2 (volume.restrict D))
    (hg : MemLp g 2 (volume.restrict D)) :
    ‖∫ x in D, f x * g x‖ ≤ Real.sqrt (ivneg_sq f) * Real.sqrt (ivneg_sq g) := by
  have h2 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  have := integral_mul_le_Lp_mul_Lq_of_nonneg h2 (μ := volume.restrict D) (f := fun x ↦ ‖f x‖)
    (g := fun x ↦ ‖g x‖) (ae_of_all _ fun _ ↦ norm_nonneg _) (ae_of_all _ fun _ ↦ norm_nonneg _)
    (by simpa using hf.norm) (by simpa using hg.norm)
  refine this.trans (le_of_eq ?_)
  simp only [ivneg_sq, Real.sqrt_eq_rpow, one_div]
  norm_num [Real.rpow_two]

/-- The product of two `L²(D)` functions is integrable. -/
theorem ivneg_integrable_mul {f g : Vec d → ℂ} (hf : MemLp f 2 (volume.restrict D))
    (hg : MemLp g 2 (volume.restrict D)) : Integrable (fun x ↦ f x * g x) (volume.restrict D) :=
  hf.integrable_mul hg

private theorem ivneg_pow_sub (e : ℝ) (n₀ : ℤ) (K : ℕ) :
    ((3 : ℝ) ^ (n₀ - K)) ^ e = ((3 : ℝ) ^ n₀) ^ e * (((3 : ℝ)⁻¹) ^ e) ^ K := by
  rw [zpow_sub₀ (by norm_num), zpow_natCast, div_eq_mul_inv, ← inv_pow,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm e]

/-- **Telescoping** (`07-inviscid.tex:160-162`, `233-236`): the abstract bound for `∫_D (F - P_{n₀}F) ψ`, with the
hypotheses on `P_nF` and `ψ - P_nψ` only at the scales `n ≤ n₀` at which they are used. -/
theorem ivneg_telescope {F ψ : Vec d → ℂ} (hF : MemLp F 2 (volume.restrict D))
    (hψ : MemLp ψ 2 (volume.restrict D)) {A B a s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 < s)
    (hκ : 0 < s - a / 2) {n₀ : ℤ} (hn₀ : n₀ ≤ 0)
    (hPm : ∀ n : ℤ, n ≤ n₀ → MemLp (ivneg_avg n F) 2 (volume.restrict D))
    (hQm : ∀ n : ℤ, n ≤ n₀ → MemLp (fun x ↦ ψ x - ivneg_avg n ψ x) 2 (volume.restrict D))
    (hP : ∀ n : ℤ, n ≤ n₀ → Real.sqrt (ivneg_sq (ivneg_avg n F)) ≤ A * ((3 : ℝ) ^ n) ^ (-a / 2))
    (hQ : ∀ n : ℤ, n ≤ n₀ → Real.sqrt (ivneg_sq (fun x ↦ ψ x - ivneg_avg n ψ x)) ≤ B * ((3 : ℝ) ^ n) ^ s) :
    ‖∫ x in D, (F x - ivneg_avg n₀ F x) * ψ x‖ ≤
      A * B * ((3 : ℝ)⁻¹) ^ (-a / 2) * (((3 : ℝ) ^ n₀) ^ (s - a / 2) / (1 - ((3 : ℝ)⁻¹) ^ (s - a / 2))) := by
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ, ivneg_cube_volume]; simp⟩
  have hFi : Integrable F (volume.restrict D) := hF.integrable (by norm_num)
  have hψi : Integrable ψ (volume.restrict D) := hψ.integrable (by norm_num)
  have hPsi : ∀ n : ℤ, n ≤ n₀ → MemLp (ivneg_avg n ψ) 2 (volume.restrict D) := fun n hn ↦ by
    have h := hψ.sub (hQm n hn)
    convert h using 1
    ext x; simp
  have hPsii : ∀ n : ℤ, n ≤ n₀ → Integrable (ivneg_avg n ψ) (volume.restrict D) := fun n hn ↦
    (hPsi n hn).integrable (by norm_num)
  set G : ℤ → ℂ := fun m ↦ ∫ x in D, ivneg_avg m F x * ψ x with hG
  have key0 : ∀ N : ℤ, N ≤ n₀ → ∫ x in D, (F x - ivneg_avg N F x) * ψ x =
      (∫ x in D, F x * ψ x) - G N := fun N hN ↦ by
    simp_rw [sub_mul]
    exact integral_sub (ivneg_integrable_mul hF hψ) (ivneg_integrable_mul (hPm N hN) hψ)
  have key1 : ∀ N : ℤ, N ≤ n₀ → ∫ x in D, F x * (ψ x - ivneg_avg N ψ x) =
      (∫ x in D, F x * ψ x) - G N := fun N hN ↦ by
    simp_rw [mul_sub]
    rw [integral_sub (ivneg_integrable_mul hF hψ) (ivneg_integrable_mul hF (hPsi N hN)), hG]
    simp only
    rw [ivneg_avg_pairing N hFi hψi]
  have key2 : ∀ n : ℤ, n ≤ n₀ → ∫ x in D, ivneg_avg (n - 1) F x * (ψ x - ivneg_avg n ψ x) =
      G (n - 1) - G n := fun n hn ↦ by
    have hn1 : n - 1 ≤ n₀ := by omega
    simp_rw [mul_sub]
    rw [integral_sub (ivneg_integrable_mul (hPm _ hn1) hψ)
      (ivneg_integrable_mul (hPm _ hn1) (hPsi n hn)), hG]
    simp only
    congr 1
    rw [ivneg_avg_pairing (n - 1) hFi (hPsii n hn),
      setIntegral_congr_fun (measurableSet_cube 0 0)
        (fun x hx ↦ by rw [ivneg_avg_avg (hn.trans hn₀) ψ hx]),
      ← ivneg_avg_pairing n hFi hψi]
  set κ := s - a / 2 with hκdef
  set c : ℝ := ((3 : ℝ)⁻¹) ^ (-a / 2) with hc
  set r : ℝ := ((3 : ℝ)⁻¹) ^ κ with hr
  set rs : ℝ := ((3 : ℝ)⁻¹) ^ s with hrs
  have h3 : (0 : ℝ) < 3⁻¹ := by norm_num
  have h31 : (3 : ℝ)⁻¹ < 1 := by norm_num
  have hr0 : 0 ≤ r := Real.rpow_nonneg h3.le _
  have hr1 : r < 1 := Real.rpow_lt_one h3.le h31 hκ
  have hrs0 : 0 ≤ rs := Real.rpow_nonneg h3.le _
  have hrs1 : rs < 1 := Real.rpow_lt_one h3.le h31 hs
  have hc0 : 0 ≤ c := Real.rpow_nonneg h3.le _
  set u₀ : ℝ := A * B * c * ((3 : ℝ) ^ n₀) ^ κ with hu₀
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n₀ := zpow_pos (by norm_num) _
  have hu0 : 0 ≤ u₀ := by positivity
  have hterm : ∀ K : ℕ, ‖G (n₀ - K - 1) - G (n₀ - K)‖ ≤ u₀ * r ^ K := fun K ↦ by
    have hn : n₀ - (K : ℤ) ≤ n₀ := by omega
    have hn1 : n₀ - (K : ℤ) - 1 ≤ n₀ := by omega
    rw [← key2 _ hn]
    refine (ivneg_cs (hPm _ hn1) (hQm _ hn)).trans ?_
    have e1 : n₀ - (K : ℤ) - 1 = n₀ - ((K + 1 : ℕ) : ℤ) := by push_cast; ring
    have b1 := hP _ hn1
    have b2 := hQ _ hn
    rw [e1, ivneg_pow_sub, ← e1] at b1
    rw [ivneg_pow_sub] at b2
    refine (mul_le_mul b1 b2 (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
    have hk : κ = s + (-a / 2) := by rw [hκdef]; ring
    rw [hu₀, hr, hk, Real.rpow_add h3, Real.rpow_add h3n, pow_succ]
    simp only [hc]
    rw [mul_pow]
    ring
  have hsum : ∀ K : ℕ, ‖G (n₀ - K) - G n₀‖ ≤ u₀ * (1 - r ^ K) / (1 - r) := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      have e : G (n₀ - ((K + 1 : ℕ) : ℤ)) - G n₀ =
          (G (n₀ - K - 1) - G (n₀ - K)) + (G (n₀ - K) - G n₀) := by
        push_cast; ring_nf
      rw [e]
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (hterm K) ih).trans (le_of_eq ?_)
      have : (1 - r) ≠ 0 := by linarith
      field_simp
      ring
  have hfin : ∀ K : ℕ, ‖∫ x in D, (F x - ivneg_avg n₀ F x) * ψ x‖ ≤
      Real.sqrt (ivneg_sq F) * (B * ((3 : ℝ) ^ n₀) ^ s) * rs ^ K + u₀ / (1 - r) := fun K ↦ by
    have hN : n₀ - (K : ℤ) ≤ n₀ := by omega
    have e : ∫ x in D, (F x - ivneg_avg n₀ F x) * ψ x =
        (∫ x in D, F x * (ψ x - ivneg_avg (n₀ - K) ψ x)) + (G (n₀ - K) - G n₀) := by
      rw [key0 _ le_rfl, key1 _ hN]; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ivneg_cs hF (hQm _ hN)).trans ?_
      have := hQ _ hN
      rw [ivneg_pow_sub] at this
      calc _ ≤ Real.sqrt (ivneg_sq F) * (B * (((3 : ℝ) ^ n₀) ^ s * rs ^ K)) := by gcongr
        _ = _ := by ring
    · refine (hsum K).trans ?_
      have : (0 : ℝ) < 1 - r := by linarith
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hu0
      have h0 : 0 ≤ r ^ K := pow_nonneg hr0 _
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.2 this.le) (by linarith)
  have ht : Filter.Tendsto (fun K : ℕ ↦ Real.sqrt (ivneg_sq F) * (B * ((3 : ℝ) ^ n₀) ^ s) * rs ^ K +
      u₀ / (1 - r)) Filter.atTop (nhds (u₀ / (1 - r))) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hrs0 hrs1).const_mul
      (Real.sqrt (ivneg_sq F) * (B * ((3 : ℝ) ^ n₀) ^ s))).add_const (u₀ / (1 - r))
  have := ge_of_tendsto' ht hfin
  refine this.trans (le_of_eq ?_)
  rw [hu₀, hr, hc, hκdef]
  ring

end IntermittentField
