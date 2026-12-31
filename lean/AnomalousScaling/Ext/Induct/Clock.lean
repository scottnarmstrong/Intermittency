module

public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.Defs.growthExponent
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.Monotone.Basic
import AnomalousScaling.Ext.Induct.Numerical
import AnomalousScaling.Ext.Range.Choice
import AnomalousScaling.Frozen.tau_properties
import AnomalousScaling.Proof.Induction.Numerical
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height-dependent growth for the pressure recurrence

*The multifractal structure*, `sections/02-results.tex:68-72` and `sections/06-pressure.tex:55-57`.
The argument uses the additive AZ clock at every residue and counts the number of errors using the
clock height.
-/

public section

open scoped ENNReal
open Real

namespace AnomalousScaling.Pressure

/-- The error `D p² γ` per block of height `h`, in terms of the AZ clock: *The multifractal
structure*, `sections/06-pressure.tex:56-59`, valid at every order `p ≥ 1`. -/
theorem pressure_depth_error_le {d h : ℕ} {cstar γ ν p R D G : ℝ} (l : ℤ) (g : ℕ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hν : 0 < ν) (hp : 1 ≤ p)
    (hρR : molecularRatio ν γ cstar l ≤ R) (hh : 0 < (h : ℝ)) (hD0 : 0 ≤ D)
    (hG' : 4 * ((d : ℝ) + 2) * D ≤ G) :
    let H := tau ν γ cstar l g
    let A := growthExponent d p
    D * (p ^ 2 * γ) * (g / (h : ℝ)) ≤
      G * A / h * min ((1 + R) * H) (H + (1 / 2 : ℝ) * log (1 + R)) ∧
    (∀ Cmol : ℝ, Cmol ≤ h → molecularRatio ν γ cstar l ≤ Cmol / h →
      D * (p ^ 2 * γ) * (g / (h : ℝ)) ≤ G * A * H / h) := by
  intro H A
  let ρ := molecularRatio ν γ cstar
  have hρ0 : 0 ≤ ρ l := by have := hcstar.1; have := hγ.1; dsimp [ρ, molecularRatio]; positivity
  obtain ⟨-, hbounds, hloss, -⟩ := tau_properties cstar hcstar γ hγ ν hν
  have hγ := hγ.1
  have hlog₁ : 1 ≤ log 3 := by
    rw [le_log_iff_exp_le (by norm_num)]
    exact exp_one_lt_d9.le.trans (by norm_num)
  have hlog₀ : 0 ≤ log 3 := zero_le_one.trans hlog₁
  have hH0 : 0 ≤ H := (by positivity : 0 ≤ log 3 * γ * g / (1 + ρ l)).trans (hbounds l g).1
  have hAlo := (Constants.growthExponent_bounds_of_one_le d hp).1
  have hA0 : 0 ≤ A := le_trans (by positivity) hAlo
  have hdepth : γ * g ≤ log 3 * γ * g :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hγ.le hlog₁) (Nat.cast_nonneg g)
  have hheight : log 3 * γ * g ≤ (1 + ρ l) * H := by
    have hden : 0 < 1 + ρ l := by linarith only [hρ0]
    simpa only [mul_comm (1 + ρ l) H] using (div_le_iff₀ hden).mp (hbounds l g).1
  have hheight' : log 3 * γ * g ≤ H + (1 / 2 : ℝ) * log (1 + R) := by
    have h := (hloss l g).2.trans (min_le_right _ _)
    have hlog := log_le_log (by linarith only [hρ0] : 0 < 1 + ρ l)
      (by linarith only [hρR] : 1 + ρ l ≤ 1 + R)
    linarith only [h, hlog]
  have hcoeff : D * p ^ 2 ≤ G * A := by
    have h := (div_le_iff₀ (by positivity : 0 < 2 * ((d : ℝ) + 2))).mp hAlo
    calc
      _ ≤ D * (A * (2 * ((d : ℝ) + 2))) := mul_le_mul_of_nonneg_left h hD0
      _ ≤ G * A := by
        have hK : 0 ≤ ((d : ℝ) + 2) * D := by positivity
        have hh := mul_le_mul_of_nonneg_right hG' hA0
        nlinarith only [hh, mul_nonneg hK hA0]
  have hmolCoeff : 2 * (D * p ^ 2) ≤ G * A := by
    have ha := (div_le_iff₀ (by positivity : 0 < 2 * ((d : ℝ) + 2))).mp hAlo
    calc
      _ ≤ 2 * D * (A * (2 * ((d : ℝ) + 2))) := by linarith only [mul_le_mul_of_nonneg_left ha hD0]
      _ = (4 * ((d : ℝ) + 2) * D) * A := by ring
      _ ≤ G * A := mul_le_mul_of_nonneg_right hG' hA0
  refine ⟨?_, fun Cmol hCmolh hmol ↦ ?_⟩
  · have hbnd := le_min ((hdepth.trans hheight).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hρR] : 1 + ρ l ≤ 1 + R) hH0))
      (hdepth.trans hheight')
    calc
      _ = D * p ^ 2 * (γ * g) / h := by ring
      _ ≤ G * A * min ((1 + R) * H) (H + 1 / 2 * log (1 + R)) / h :=
        div_le_div_of_nonneg_right (mul_le_mul hcoeff hbnd (by positivity)
          ((by positivity : 0 ≤ D * p ^ 2).trans hcoeff)) hh.le
      _ = _ := by ring
  · have hρ₁ : ρ l ≤ 1 := hmol.trans ((div_le_iff₀ hh).mpr (by simpa only [one_mul] using hCmolh))
    have hdepth' : γ * g ≤ 2 * H := (hdepth.trans hheight).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hρ₁]) hH0)
    calc
      _ = D * p ^ 2 * (γ * g) / h := by ring
      _ ≤ D * p ^ 2 * (2 * H) / h :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdepth' (by positivity)) hh.le
      _ = 2 * (D * p ^ 2) * H / h := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmolCoeff hH0) hh.le

/-- Scalar growth in the AZ clock from the *multifractal structure* step. The sequence is indexed by
offsets from the bottom scale and the residue data by block index. -/
theorem pressure_growth_of_recurrence (d j J : ℕ) (hJ : j + 2 ≤ J)
    (C : ℝ) (hC : 1 ≤ C) :
    ∃ c D G : ℝ, 0 < c ∧ 1 ≤ D ∧ 1 ≤ G ∧
    ∀ {cstar γ ν p R : ℝ} {h : ℕ} (l : ℤ),
      0 < cstar → cstar ≤ 3 / 2 → 0 < ν → 0 < γ → γ ≤ 1 / 256 →
      1 ≤ p → p ≤ 2 → p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) →
      0 ≤ R → molecularRatio ν γ cstar l ≤ R →
      γ * (h : ℝ) ^ 9 ≤ 1 → D * (1 + R) ≤ h →
    ∀ (x : ℕ → ℝ≥0∞),
      (∀ g, g ≤ J * h → 0 < (x g).toReal ∧ |log (x g).toReal| ≤ C * p * sqrt γ) →
    ∀ (β μ : Fin h → ℕ → ℝ),
      (∀ r a, |β r a| ≤ C * sqrt γ) →
      (∀ r b, J ≤ b → |μ r b| ≤ C * γ * (h : ℝ) ^ 4) →
      (∀ r b, J ≤ b → |(1 + β r (b - 1 - j)) * μ r b - β r b + β r (b - 1)| ≤ C * γ) →
      let X (r : Fin h) (a : ℕ) := x ((r : ℕ) + a * h)
      let Δ (r : Fin h) (a : ℕ) := tau ν γ cstar (l + ((r : ℕ) + (a - 1) * h : ℕ)) h
      (∀ r b, J ≤ b →
        (∀ a a', a ≤ a' → a' ≤ b - 1 →
          0 < X r a ∧ X r a < ⊤ ∧ X r a ≤ ENNReal.ofReal 2 * X r a' ∧
          x 0 ≤ ENNReal.ofReal 2 * X r a') →
        X r b < ⊤ ∧ |(X r b).toReal - exp (growthExponent d p * Δ r b) * (X r (b - 1)).toReal -
          p * μ r b * (X r (b - 1 - j)).toReal| ≤
          C * γ * ((X r (b - 1)).toReal + (X r (b - 1 - j)).toReal)) →
      let y (r : Fin h) (a : ℕ) := (X r a).toReal / (1 + β r a) ^ p
      (∀ r a a', a ≤ a' → 0 < X r a ∧ X r a < ⊤ ∧
        X r a ≤ ENNReal.ofReal (3 / 2) * X r a' ∧ x 0 ≤ ENNReal.ofReal (3 / 2) * X r a') ∧
      (∀ r b, J ≤ b → 0 < y r (b - 1) ∧
        |y r b / y r (b - 1) - exp (growthExponent d p * Δ r b)| ≤ D * p ^ 2 * γ) ∧
      (∀ r, MonotoneOn (y r) (Set.Ici (J - 1))) ∧
      ∀ g, 0 < x g ∧ x g < ⊤ ∧
        let H := tau ν γ cstar l g
        let A := growthExponent d p
        |log ((x g).toReal / (x 0).toReal) - A * H| ≤
          G * p * sqrt γ + G * A / h * min ((1 + R) * H) (H + (1 / 2 : ℝ) * log (1 + R)) ∧
        (∀ Cmol : ℝ, 0 ≤ Cmol → Cmol ≤ h → molecularRatio ν γ cstar l ≤ Cmol / h →
          |log ((x g).toReal / (x 0).toReal) - A * H| ≤ G * p * sqrt γ + G * A * H / h) := by
  obtain ⟨D, hD, hind⟩ := residue_pressure_of_recurrence d j J hJ C hC
  let c := (sqrt (2 * D))⁻¹
  let G := D + 2 * C + 2 * (J : ℝ) + 4 * ((d : ℝ) + 2) * D
  have hc : 0 < c := inv_pos.mpr (sqrt_pos.mpr (by linarith only [hD]))
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hDG : D + 2 * C + 2 * (J : ℝ) ≤ G := le_add_of_nonneg_right (by positivity)
  have hG : 1 ≤ G := (by linarith only [hD, hC, Nat.cast_nonneg (α := ℝ) J] :
    1 ≤ D + 2 * C + 2 * (J : ℝ)).trans hDG
  refine ⟨c, D, G, hc, hD, hG, ?_⟩
  intro cstar γ ν p R h l hcstar hcstar' hν hγ hγ' hp hp₂ hpr hR hρR hnine hbig x hinit β μ hβ hμ
    hmean X Δ hrec y
  let ρ := molecularRatio ν γ cstar
  let τ := tau ν γ cstar
  have hρ0 (k : ℤ) : 0 ≤ ρ k := by dsimp [ρ, molecularRatio]; positivity
  obtain ⟨hadd, hbounds, -, hanti⟩ := tau_properties cstar ⟨hcstar, hcstar'⟩ γ ⟨hγ, hγ'⟩ ν hν
  have hlog₁ : 1 ≤ log 3 := by
    rw [le_log_iff_exp_le (by norm_num)]
    exact exp_one_lt_d9.le.trans (by norm_num)
  have hlog₂ : log 3 ≤ 2 := log_three_lt_d9.le.trans (by norm_num)
  have hlog₀ : 0 ≤ log 3 := zero_le_one.trans hlog₁
  have hh₁ : 1 ≤ (h : ℝ) := hD.trans
    ((le_mul_of_one_le_right hD0 (by linarith only [hR])).trans hbig)
  have hh : 0 < (h : ℝ) := zero_lt_one.trans_le hh₁
  have hhN : 0 < h := Nat.cast_pos.mp hh
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hrange : 2 * D * (p ^ 2 * γ * h) ≤ 1 := by
    rw [rpow_neg (by positivity), ← sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (sqrt_pos.mpr (by positivity))] at hpr
    have hs := (sq_le_sq₀ (mul_nonneg hp0.le (sqrt_nonneg _)) hc.le).mpr hpr
    rw [mul_pow, sq_sqrt (by positivity)] at hs
    have hc2 : c ^ 2 = (2 * D)⁻¹ := by dsimp [c]; rw [inv_pow, sq_sqrt (by positivity)]
    rw [hc2] at hs
    calc
      _ = 2 * D * (p ^ 2 * (γ * h)) := by ring
      _ ≤ 2 * D * (2 * D)⁻¹ := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hτ0 (g : ℕ) : 0 ≤ τ l g :=
    (by have := hρ0 l; positivity : 0 ≤ log 3 * γ * g / (1 + ρ l)).trans (hbounds l g).1
  have hΔ (r : Fin h) (a : ℕ) : γ * h / (1 + R) ≤ Δ r a ∧ Δ r a ≤ 2 * γ * h := by
    let k : ℤ := l + ((r : ℕ) + (a - 1) * h : ℕ)
    have hkl : l ≤ k := le_add_of_nonneg_right (Int.natCast_nonneg _)
    have hρk : ρ k ≤ R := (hanti hkl).trans hρR
    have hden : 0 < 1 + ρ k := by linarith only [hρ0 k]
    refine ⟨?_, (hbounds k h).2.trans ?_⟩
    · calc
        _ ≤ γ * h / (1 + ρ k) :=
          div_le_div_of_nonneg_left (by positivity) hden (by linarith only [hρk])
        _ ≤ log 3 * γ * h / (1 + ρ k) := by
          apply div_le_div_of_nonneg_right _ hden.le
          exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hγ.le hlog₁) hh.le
        _ ≤ _ := (hbounds k h).1
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog₂ hγ.le) hh.le
  have hinitX (r : Fin h) (a : ℕ) (ha : a < J) :
      0 < (X r a).toReal ∧ |log (X r a).toReal| ≤ C * p * sqrt γ := by
    apply hinit
    calc
      _ ≤ (a + 1) * h := by rw [Nat.add_mul, one_mul]; have := r.isLt; omega
      _ ≤ J * h := Nat.mul_le_mul_right h ha
  have hbase := hinit 0 (Nat.zero_le _)
  have Hres (r : Fin h) := hind hγ hp hR hnine hrange hbig (X r) (x 0) hbase.1 hbase.2
    (Δ r) (β r) (μ r) (hΔ r) (hinitX r) (hβ r) (hμ r) (hmean r) (hrec r)
  refine ⟨fun r ↦ (Hres r).1, fun r ↦ (Hres r).2.1, fun r ↦ (Hres r).2.2.1, ?_⟩
  intro g
  let r : Fin h := ⟨g % h, Nat.mod_lt _ hhN⟩
  let b := g / h
  let k := J - 1
  have hk : k + 1 = J := by dsimp [k]; omega
  have hg : (r : ℕ) + b * h = g := by dsimp [r, b]; rw [mul_comm]; exact Nat.mod_add_div g h
  have hXg : X r b = x g := congrArg x hg
  have hposX (a : ℕ) : 0 < (X r a).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨((Hres r).1 a a le_rfl).1, ((Hres r).1 a a le_rfl).2.1⟩
  have hposg : 0 < (x g).toReal := hXg ▸ hposX b
  let A := growthExponent d p
  let T (a : ℕ) := τ l ((r : ℕ) + a * h)
  let H := τ l g
  obtain ⟨hAlo, hAhi, -⟩ := Constants.growthExponent_bounds_of_one_le d hp
  have hA0 : 0 ≤ A := le_trans (by positivity) hAlo
  have hγh : γ * h ≤ sqrt γ := by
    have hpw : (h : ℝ) ^ 2 ≤ (h : ℝ) ^ 9 := pow_le_pow_right₀ hh₁ (by decide)
    have hγh₂ := (mul_le_mul_of_nonneg_left hpw hγ.le).trans hnine
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt hγ.le, mul_pow, pow_two γ, mul_assoc]
    exact mul_le_of_le_one_right hγ.le hγh₂
  have hfirst (a : ℕ) (ha : a < J) :
      |log ((X r a).toReal / (x 0).toReal) - A * T a| ≤
        (2 * C + 2 * (J : ℝ)) * (p * sqrt γ) := by
    have hNat : (r : ℕ) + a * h ≤ J * h := calc
      _ ≤ (a + 1) * h := by rw [Nat.add_mul, one_mul]; have := r.isLt; omega
      _ ≤ _ := Nat.mul_le_mul_right _ ha
    have hT : T a ≤ 2 * (J : ℝ) * sqrt γ := calc
      _ ≤ log 3 * γ * ((r : ℕ) + a * h : ℕ) := (hbounds l _).2
      _ ≤ 2 * γ * ((J : ℝ) * h) := mul_le_mul
        (mul_le_mul_of_nonneg_right hlog₂ hγ.le) (by exact_mod_cast hNat) (by positivity) (by positivity)
      _ = 2 * (J : ℝ) * (γ * h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hγh (by positivity)
    have hAT : A * T a ≤ (2 * (J : ℝ)) * (p * sqrt γ) :=
      (mul_le_mul (hAhi.trans (by nlinarith only [mul_nonneg hp0.le (sub_nonneg.mpr hp₂)]))
        hT (hτ0 _) hp0.le).trans_eq (by ring)
    rw [log_div (hposX a).ne' hbase.1.ne']
    refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl |>.trans ?_)
    rw [abs_of_nonneg (mul_nonneg hA0 (hτ0 _))]
    exact (add_le_add (add_le_add (hinitX r a ha).2 hbase.2) hAT).trans_eq (by ring)
  have hgrowth :
      |log ((x g).toReal / (x 0).toReal) - A * H| ≤
        (D + 2 * C + 2 * (J : ℝ)) * (p * sqrt γ) + D * (p ^ 2 * γ) * (g / (h : ℝ)) := by
    have hcoef : 0 ≤ D * (p ^ 2 * γ) * (g / (h : ℝ)) := by positivity
    by_cases hb : b < J
    · rw [← hXg, show H = T b from (congrArg (τ l) hg).symm]
      exact (hfirst b hb).trans (by
        nlinarith only [hcoef, mul_nonneg hD0 (mul_nonneg hp0.le (sqrt_nonneg γ))])
    have hkb : k ≤ b := by omega
    have hkJ : k < J := by omega
    have htel : ∑ a ∈ Finset.Icc J b, Δ r a = T b - T k := by
      rw [← Proof.residue_sum_increments T hkb, hk]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha₁ : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
      have he : (r : ℕ) + (a - 1) * h + h = (r : ℕ) + a * h := by
        rw [add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha₁]
      have h := hadd l ((r : ℕ) + (a - 1) * h) h
      rw [he] at h
      exact eq_sub_of_add_eq' h.symm
    have hsum := (Hres r).2.2.2 b (by omega)
    rw [htel] at hsum
    have hcount : ((b : ℝ) - J + 1) ≤ g / (h : ℝ) := by
      have hNat : (b - k) * h ≤ g := (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (by omega)
      have hCast : ((b - k : ℕ) : ℝ) * h ≤ g := by exact_mod_cast hNat
      rw [Nat.cast_sub hkb] at hCast
      have hk' : (k : ℝ) + 1 = (J : ℝ) := by exact_mod_cast hk
      rw [le_div_iff₀ hh]
      convert hCast using 1
      rw [← hk']
      ring
    have hsum' := hsum.trans (show _ ≤ D * (p * sqrt γ) + D * (p ^ 2 * γ) * (g / (h : ℝ)) by
      apply add_le_add (by ring_nf; exact le_rfl)
      rw [show D * ((b : ℝ) - J + 1) * p ^ 2 * γ =
        D * (p ^ 2 * γ) * ((b : ℝ) - J + 1) by ring]
      exact mul_le_mul_of_nonneg_left hcount (by positivity))
    have hsplit : log ((x g).toReal / (x 0).toReal) - A * H =
        (log ((X r k).toReal / (x 0).toReal) - A * T k) +
        (log ((X r b).toReal / (X r k).toReal) - A * (T b - T k)) := by
      rw [← hXg, show H = T b from (congrArg (τ l) hg).symm,
        log_div (hposX b).ne' hbase.1.ne', log_div (hposX k).ne' hbase.1.ne',
        log_div (hposX b).ne' (hposX k).ne']
      ring
    rw [hsplit]
    exact (abs_add_le ..).trans ((add_le_add (hfirst k hkJ) hsum').trans_eq (by ring))
  have hstartG := mul_le_mul_of_nonneg_right hDG (mul_nonneg hp0.le (sqrt_nonneg γ))
  have herr := pressure_depth_error_le (d := d) l g ⟨hcstar, hcstar'⟩ ⟨hγ, hγ'⟩ hν hp hρR hh hD0
    (le_add_of_nonneg_left (by positivity) : 4 * ((d : ℝ) + 2) * D ≤ G)
  exact ⟨(ENNReal.toReal_pos_iff.mp hposg).1, (ENNReal.toReal_pos_iff.mp hposg).2,
    hgrowth.trans (add_le_add (hstartG.trans_eq (by ring)) herr.1),
    fun Cmol _ hCmolh hmol ↦ hgrowth.trans
      (add_le_add (hstartG.trans_eq (by ring)) (herr.2 Cmol hCmolh hmol))⟩

end AnomalousScaling.Pressure
