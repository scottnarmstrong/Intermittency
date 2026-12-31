module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import SpontaneousStochasticity.Energy.TailExponents

/-! # The uniform cost of the complement of the good event -/

public section

namespace SpontaneousStochasticity.Energy

/-- The order-64 exceptional-event cost satisfies the two exponential bounds
of sections/06-rate.tex:264–272. The constants `a` and `b` are the fixed
tail coefficients `c * η²` and `csg * ρ²`. -/
theorem block_exceptional_cost_bound (d : ℕ) {b : ℝ} (hb : 0 < b) :
    let L := ((d : ℝ) / 2 + 1 / 4) * Real.log 3
    ∃ cH : ℝ, 0 < cH ∧ cH ≤ 1 ∧ L * cH ^ 2 ≤ b / 512 ∧
      ∀ {a C c1 γ h q : ℝ}, 0 ≤ C → 0 < c1 → c1 ≤ cH → 0 < γ →
        h ≤ c1 / Real.sqrt γ → 0 ≤ q →
        q ≤ C * Real.exp (-a / γ) + Real.exp 1 * Real.exp (-b / (c1 * Real.sqrt γ)) →
        (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * h) * q ^ (1 / 256 : ℝ) ≤
          C ^ (1 / 256 : ℝ) * Real.exp (L / Real.sqrt γ - a / (256 * γ)) +
            Real.exp (1 / 256) * Real.exp (-b / (512 * Real.sqrt γ)) := by
  intro L
  have hL : 0 < L := mul_pos (by positivity) (Real.log_pos (by norm_num))
  obtain ⟨cH, hcH, hcH1, hwidth, hexp⟩ := block_exceptional_exponents (a := 0) hL hb
  refine ⟨cH, hcH, hcH1, hwidth, ?_⟩
  intro a C c1 γ h q hC hc1 hc1H hγ hh hq htail
  let t : ℝ := 1 / 256
  let s := Real.sqrt γ
  have hs : 0 < s := Real.sqrt_pos.2 hγ
  have ht : 0 ≤ t := by norm_num [t]
  have h3 : (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * h) ≤ Real.exp (L * c1 / s) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    apply Real.exp_le_exp.mpr
    calc
      _ = L * h := by dsimp only [L]; ring
      _ ≤ L * (c1 / s) := mul_le_mul_of_nonneg_left hh hL.le
      _ = _ := by ring
  have hq' := (Real.rpow_le_rpow hq htail ht).trans
    (Real.rpow_add_le_add_rpow (mul_nonneg hC (Real.exp_nonneg _))
      (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) ht (by norm_num [t]))
  have h1 : (C * Real.exp (-a / γ)) ^ t = C ^ t * Real.exp (-a / (256 * γ)) := by
    rw [Real.mul_rpow hC (Real.exp_nonneg _), ← Real.exp_mul]
    congr 2
    dsimp only [t]
    ring
  have h2 : (Real.exp 1 * Real.exp (-b / (c1 * s))) ^ t =
      Real.exp (1 / 256) * Real.exp (-b / (256 * c1 * s)) := by
    rw [Real.mul_rpow (Real.exp_nonneg _) (Real.exp_nonneg _), ← Real.exp_mul,
      ← Real.exp_mul, one_mul]
    congr 2
    dsimp only [t]
    ring
  rw [h1, h2] at hq'
  have he2 := (hexp hc1 hc1H hγ).2
  have he1 : L * c1 / s - a / (256 * γ) ≤ L / s - a / (256 * γ) := by
    apply sub_le_sub_right
    apply div_le_div_of_nonneg_right _ hs.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hc1H.trans hcH1) hL.le
  calc
    _ ≤ Real.exp (L * c1 / s) * _ := mul_le_mul h3 hq' (Real.rpow_nonneg hq t) (Real.exp_nonneg _)
    _ = C ^ t * Real.exp (L * c1 / s - a / (256 * γ)) +
          Real.exp (1 / 256) * Real.exp (L * c1 / s - b / (256 * c1 * s)) := by
      rw [mul_add, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add]
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he1) (Real.rpow_nonneg hC t))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he2) (Real.exp_nonneg _))

/-- After fixing the tolerance and choosing the width cutoff, one may make
the exceptional-event cost uniformly as small as desired by decreasing
the common small-disorder threshold, as in sections/06-rate.tex:273. -/
theorem block_exceptional_cost_small (d : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ cH : ℝ, 0 < cH ∧ cH ≤ 1 ∧
      ∀ {a C ε : ℝ}, 0 < a → 0 ≤ C → 0 < ε →
        ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧
          ∀ {c1 γ h q : ℝ}, 0 < c1 → c1 ≤ cH → 0 < γ → γ ≤ γ₀ →
            h ≤ c1 / Real.sqrt γ → 0 ≤ q →
            q ≤ C * Real.exp (-a / γ) + Real.exp 1 * Real.exp (-b / (c1 * Real.sqrt γ)) →
            (3 : ℝ) ^ (((d : ℝ) / 2 + 1 / 4) * h) * q ^ (1 / 256 : ℝ) ≤ ε := by
  let L := ((d : ℝ) / 2 + 1 / 4) * Real.log 3
  have hL : 0 < L := mul_pos (by positivity) (Real.log_pos (by norm_num))
  obtain ⟨cH, hcH, hcH1, _, hcost⟩ := block_exceptional_cost_bound d hb
  refine ⟨cH, hcH, hcH1, ?_⟩
  intro a C ε ha hC hε
  let A := C ^ (1 / 256 : ℝ) + Real.exp (1 / 256)
  have hA : 0 < A := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hC _) (Real.exp_pos _)
  let T := A / ε
  have hT : 0 < T := div_pos hA hε
  let δ := min (a / (512 * L)) (b / (512 * T))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let γ₀ := min (1 / 32) (min (δ ^ 2) (a / (512 * T)))
  have hγ₀ : 0 < γ₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨γ₀, hγ₀, min_le_left _ _, ?_⟩
  intro c1 γ h q hc1 hc1H hγ hsmall hh hq htail
  let s := Real.sqrt γ
  have hs : 0 < s := Real.sqrt_pos.2 hγ
  have hs' : s ≤ δ := by
    have hg : γ ≤ δ ^ 2 := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
    simpa only [Real.sqrt_sq hδ.le] using Real.sqrt_le_sqrt hg
  have hsL : 512 * L * s ≤ a := by
    simpa only [mul_comm s] using (le_div_iff₀ (show 0 < 512 * L by positivity)).mp
      (show s ≤ a / (512 * L) from hs'.trans (min_le_left _ _))
  have he1 : L / s - a / (256 * γ) ≤ -T := by
    have hs2 : s ^ 2 = γ := Real.sq_sqrt hγ.le
    have hbnd : L / s ≤ a / (512 * γ) := by
      apply (div_le_div_iff₀ hs (show 0 < 512 * γ by positivity)).mpr
      rw [← hs2]
      calc
        L * (512 * s ^ 2) = (512 * L * s) * s := by ring
        _ ≤ a * s := mul_le_mul_of_nonneg_right hsL hs.le
    have hgT : γ ≤ a / (512 * T) :=
      hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have htγ : T ≤ a / (512 * γ) := by
      apply (le_div_iff₀ (show 0 < 512 * γ by positivity)).mpr
      rw [show T * (512 * γ) = γ * (512 * T) by ring]
      exact (le_div_iff₀ (show 0 < 512 * T by positivity)).mp hgT
    linarith only [hbnd, htγ, show a / (256 * γ) = 2 * (a / (512 * γ)) by ring]
  have he2 : -b / (512 * s) ≤ -T := by
    rw [neg_div, neg_le_neg_iff]
    apply (le_div_iff₀ (show 0 < 512 * s by positivity)).mpr
    rw [show T * (512 * s) = s * (512 * T) by ring]
    exact (le_div_iff₀ (show 0 < 512 * T by positivity)).mp (hs'.trans (min_le_right _ _))
  have heB : A * Real.exp (-T) ≤ ε := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    calc
      A = ε * T := by dsimp only [T]; field_simp
      _ ≤ ε * Real.exp T := mul_le_mul_of_nonneg_left
        (show T ≤ Real.exp T from (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp T)) hε.le
  refine (hcost hC hc1 hc1H hγ hh hq htail).trans ?_
  calc
    _ ≤ C ^ (1 / 256 : ℝ) * Real.exp (-T) + Real.exp (1 / 256) * Real.exp (-T) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he1) (Real.rpow_nonneg hC _))
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he2) (Real.exp_nonneg _))
    _ = A * Real.exp (-T) := by rw [← add_mul]
    _ ≤ ε := heB

end SpontaneousStochasticity.Energy
