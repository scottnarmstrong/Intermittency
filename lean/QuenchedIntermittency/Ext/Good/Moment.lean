module

public import QuenchedIntermittency.Lower.Main.RetainedMoment
public import AnomalousScaling.Frozen.Defs.growthExponent
import QuenchedIntermittency.Ext.Good.SlopeMass

/-! # The subquadratic lower moment on a charged cube

The deterministic last step of *The multifractal structure*, `06-pressure.tex:161`, converts the
retained mass and the ceiling to the lower bound on the parent cube.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- After the affine comparison, aggregate the fine-cell moments and apply the
scale comparison at (p<2). The latter is the normalized Lemma 5.5 input,
after choosing the residue. Here (L=m-l) and (D=m-m'+k). -/
theorem qgood_interior_moment_of_retained_cells_of_one_le {d : ℕ} [NeZero d] {n l m' : ℤ}
    (hnl : n ≤ l) (hlm : l ≤ m') (y : Fin d → ℤ)
    (G : Finset (Fin d → ℤ)) (hG : (G : Set (Fin d → ℤ)) ⊆ lowCellsOf l m' y)
    (r F : (Fin d → ℤ) → ℝ) (hr : ∀ q, 0 ≤ r q) (hF : ∀ z, 0 ≤ F z)
    {p a c η K k γ Cα Cexp h L D Cs : ℝ} (hp : 1 ≤ p) (hp₂ : p < 2)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hη : 0 ≤ η) (hK : 1 ≤ K) (hk : 0 ≤ k)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hα : 0 ≤ Cα) (hexp : 0 ≤ Cexp) (hh : 1 ≤ h)
    (hL : 0 ≤ L) (hLD : L ≤ D) (hCs : 0 ≤ Cs)
    (Sₗ Sₘ : ℝ≥0∞)
    (hmass : c * η * (3 : ℝ) ^ (γ * L) ≤ (∑ q ∈ G, r q ^ 2) / ((lowCellsOf l m' y).ncard : ℝ))
    (hceiling : ∀ q ∈ G, r q ^ 2 ≤ K * (k + 3) ^ 12 * (3 : ℝ) ^ ((γ + 2 * Cα * Real.sqrt γ) * L))
    (hcell : ∀ q ∈ G, ENNReal.ofReal (a * r q ^ p) * Sₗ ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n l q) fun z ↦ F z.1))
    (hscale : ENNReal.ofReal (Cs * (3 : ℝ) ^ (-(γ * growthExponent d p * (1 + Cexp / h) * L))) * Sₘ ≤ Sₗ) :
    ENNReal.ofReal (a * c * Cs / K * η * ((k + 3) ^ 6)⁻¹ *
      (3 : ℝ) ^ (-((Cα + Cexp) * Real.sqrt γ * D))) * Sₘ ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦ F z.1) := by
  let N := ((lowCellsOf l m' y).ncard : ℝ)
  let t := p / 2 - 1
  let H := K * (k + 3) ^ 12 * (3 : ℝ) ^ ((γ + 2 * Cα * Real.sqrt γ) * L)
  let Y := c * η * (3 : ℝ) ^ (γ * L) * H ^ t
  have ht : -1 / 2 ≤ t := by dsimp [t]; linarith only [hp]
  have hk₁ : 1 ≤ k + 3 := by linarith only [hk]
  have hmass' : Y ≤ (∑ q ∈ G, r q ^ p) / N := by
    refine (mul_le_mul_of_nonneg_right hmass (Real.rpow_nonneg (by dsimp [H]; positivity) _)).trans ?_
    have hw := qgood_weighted_slope_mass G (fun _ ↦ (1 : ℝ)) r (by linarith only [hp]) hp₂.le
      (fun _ _ ↦ zero_le_one) (fun q _ ↦ hr q) hceiling
    simp only [one_mul] at hw
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hw (by positivity)
  have hagg := qilowC_retained_moment_of_slope_moment hnl hlm y G hG r F hr hF ha Sₗ hmass' hcell
  have hA : growthExponent d p ≤ p / 2 := by
    unfold growthExponent
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith only [mul_nonneg (show 0 ≤ p by linarith only [hp]) (show 0 ≤ 2 - p by linarith only [hp₂])]
  have hA₁ : growthExponent d p ≤ 1 := hA.trans (by linarith only [hp₂])
  have hterm : γ * growthExponent d p * (1 + Cexp / h) ≤ γ * (p / 2) + γ * Cexp := by
    have hex : Cexp / h ≤ Cexp := (div_le_iff₀ (by linarith only [hh])).2
      (le_mul_of_one_le_right hexp hh)
    have hprod := mul_le_mul hA₁ hex (div_nonneg hexp (by linarith only [hh])) zero_le_one
    rw [one_mul] at hprod
    calc
      _ = γ * (growthExponent d p + growthExponent d p * (Cexp / h)) := by ring
      _ ≤ γ * (p / 2 + Cexp) := mul_le_mul_of_nonneg_left (add_le_add hA hprod) hγ
      _ = _ := by ring
  have hγs : γ ≤ Real.sqrt γ := by
    have h := Real.sqrt_le_sqrt hγ₁
    rw [Real.sqrt_one] at h
    nlinarith only [Real.sq_sqrt hγ, mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg γ)]
  have he : -((Cα + Cexp) * Real.sqrt γ * D) ≤
      γ * L + ((γ + 2 * Cα * Real.sqrt γ) * L) * t -
        γ * growthExponent d p * (1 + Cexp / h) * L := by
    have h₁ := mul_le_mul_of_nonneg_right hterm hL
    have h₂ := mul_le_mul_of_nonneg_left ht (mul_nonneg hα (mul_nonneg (Real.sqrt_nonneg γ) hL))
    have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγs hexp) hL
    have h₄ := mul_le_mul_of_nonneg_left hLD (mul_nonneg (add_nonneg hα hexp) (Real.sqrt_nonneg γ))
    dsimp only [t] at h₂ ⊢
    linarith only [h₁, h₂, h₃, h₄]
  have hK' : K⁻¹ ≤ K ^ t := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hK (by linarith only [ht])
  have hk' : ((k + 3) ^ 6)⁻¹ ≤ ((k + 3) ^ (12 : ℕ)) ^ t := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast (k + 3) 6, ← Real.rpow_mul (by linarith only [hk]),
      ← Real.rpow_natCast (k + 3) 12, ← Real.rpow_mul (by linarith only [hk])]
    exact Real.rpow_le_rpow_of_exponent_le hk₁ (by push_cast; linarith only [ht])
  let E := -(γ * growthExponent d p * (1 + Cexp / h) * L)
  have hcoef : a * c * Cs / K * η * ((k + 3) ^ 6)⁻¹ *
      (3 : ℝ) ^ (-((Cα + Cexp) * Real.sqrt γ * D)) ≤ a * Y * (Cs * (3 : ℝ) ^ E) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) he
    calc
      _ = (a * c * Cs * η) * (K⁻¹ * ((k + 3) ^ 6)⁻¹) *
          (3 : ℝ) ^ (-((Cα + Cexp) * Real.sqrt γ * D)) := by ring
      _ ≤ (a * c * Cs * η) * (K ^ t * ((k + 3) ^ (12 : ℕ)) ^ t) *
          (3 : ℝ) ^ (γ * L + ((γ + 2 * Cα * Real.sqrt γ) * L) * t + E) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul hK' hk' (by positivity)
          (Real.rpow_nonneg (by linarith only [hK]) _)) (by positivity)) hpow (by positivity) (by positivity)
      _ = _ := by
        dsimp only [Y, H]
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by linarith only [hK]) (by positivity),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_add three_pos, Real.rpow_add three_pos]
        ring
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl).trans ?_
  rw [ENNReal.ofReal_mul (by dsimp [Y]; positivity : 0 ≤ a * Y), mul_assoc]
  exact (mul_le_mul' le_rfl hscale).trans hagg

/-- After the affine comparison, aggregate the fine-cell moments and apply the
scale comparison at (p<2). The latter is the normalized Lemma 5.5 input,
after choosing the residue. Here (L=m-l) and (D=m-m'+k). -/
theorem qgood_interior_moment_of_retained_cells {d : ℕ} [NeZero d] {n l m' : ℤ}
    (hnl : n ≤ l) (hlm : l ≤ m') (y : Fin d → ℤ)
    (G : Finset (Fin d → ℤ)) (hG : (G : Set (Fin d → ℤ)) ⊆ lowCellsOf l m' y)
    (r F : (Fin d → ℤ) → ℝ) (hr : ∀ q, 0 ≤ r q) (hF : ∀ z, 0 ≤ F z)
    {p a c η K k γ Cα Cexp h L D Cs : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hη : 0 ≤ η) (hK : 1 ≤ K) (hk : 0 ≤ k)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hα : 0 ≤ Cα) (hexp : 0 ≤ Cexp) (hh : 1 ≤ h)
    (hL : 0 ≤ L) (hLD : L ≤ D) (hCs : 0 ≤ Cs)
    (Sₗ Sₘ : ℝ≥0∞)
    (hmass : c * η * (3 : ℝ) ^ (γ * L) ≤ (∑ q ∈ G, r q ^ 2) / ((lowCellsOf l m' y).ncard : ℝ))
    (hceiling : ∀ q ∈ G, r q ^ 2 ≤ K * (k + 3) ^ 12 * (3 : ℝ) ^ ((γ + 2 * Cα * Real.sqrt γ) * L))
    (hcell : ∀ q ∈ G, ENNReal.ofReal (a * r q ^ p) * Sₗ ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n l q) fun z ↦ F z.1))
    (hscale : ENNReal.ofReal (Cs * (3 : ℝ) ^ (-(γ * growthExponent d p * (1 + Cexp / h) * L))) * Sₘ ≤ Sₗ) :
    ENNReal.ofReal (a * c * Cs / K * η * ((k + 3) ^ 6)⁻¹ *
      (3 : ℝ) ^ (-((Cα + Cexp) * Real.sqrt γ * D))) * Sₘ ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦ F z.1) :=
  qgood_interior_moment_of_retained_cells_of_one_le hnl hlm y G hG r F hr hF hp.le hp₂ ha hc hη hK hk hγ hγ₁
    hα hexp hh hL hLD hCs Sₗ Sₘ hmass hceiling hcell hscale

end QuenchedIntermittency
