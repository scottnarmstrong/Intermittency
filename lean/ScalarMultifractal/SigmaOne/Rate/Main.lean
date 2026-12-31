module

public import ScalarMultifractal.Frozen.Defs.sigmaOneLegendre
import ScalarMultifractal.SigmaOne.Rate.Legendre
import ScalarMultifractal.SigmaOne.Rate.Minimum

/-! # The functions `J` and `K_d` (Lemma 9.3)

Source: `sections/09-thin.tex:36-43`. The statement, from the cone minimization of `Rate.Minimum`
and the Legendre transform of `Rate.Legendre`. -/

public section

namespace ScalarMultifractal

open SigmaOne.Rate

noncomputable section

/-- Lemma 9.3 (the functions `J` and `K_d`, `09-thin.tex:36–43`). (a) `J` is finite (the minimum
defining it is attained) and continuous on `[−1, ∞)`, `J(x_*) = 0`, `J` is nonincreasing on
`[−1, x_*]` and nondecreasing on `[x_*, ∞)`, and `J = J_e` on `[x_*, ∞)`. (b) For `q < 0`,
`K_d(q) ≤ 2q(q − 1)/(d + 2)`, with equality if and only if `q ≥ −1/2`. -/
theorem sigmaOneRate_props (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    let xs : ℝ := -(2 / ((d : ℝ) + 2))
    let k : ℝ := (d : ℝ) / (((d : ℝ) - 1) * (d + 2))
    (∀ (x : ℝ) (hx : -1 ≤ x), ∃ z : Fin d → ℝ, ∑ i, z i = 0 ∧
      2 * Finset.univ.sup' Finset.univ_nonempty z - 1 = x ∧
      sigmaOneRate (d := d) hd x hx = (∑ i, (z i - qrDrift d hd i) ^ 2) / (2 * k)) ∧
    Continuous (fun x : Set.Ici (-1 : ℝ) ↦ sigmaOneRate (d := d) hd x.1 x.2) ∧
    (∀ hx : -1 ≤ xs, sigmaOneRate (d := d) hd xs hx = 0) ∧
    (∀ (y y' : ℝ) (hy : -1 ≤ y) (hy' : -1 ≤ y'), y ≤ y' → y' ≤ xs →
      sigmaOneRate (d := d) hd y' hy' ≤ sigmaOneRate (d := d) hd y hy) ∧
    (∀ (y y' : ℝ) (hy : -1 ≤ y) (hy' : -1 ≤ y'), xs ≤ y → y ≤ y' →
      sigmaOneRate (d := d) hd y hy ≤ sigmaOneRate (d := d) hd y' hy') ∧
    (∀ (x : ℝ) (hx : -1 ≤ x), xs ≤ x →
      sigmaOneRate (d := d) hd x hx = ((d : ℝ) + 2) / 8 * (x - xs) ^ 2) ∧
    ∀ q : ℝ, q < 0 →
      sigmaOneLegendre (d := d) hd q ≤ 2 * q * (q - 1) / ((d : ℝ) + 2) ∧
      (sigmaOneLegendre (d := d) hd q = 2 * q * (q - 1) / ((d : ℝ) + 2) ↔ -(1 / 2) ≤ q) := by
  have : NeZero d := ⟨by omega⟩
  exact ⟨fun _ hx ↦ exists_sigmaOneRate_eq hd hx, continuous_sigmaOneRate hd,
    fun hx ↦ by rw [sigmaOneRate_eq_quadratic hd hx le_rfl, sub_self]; ring,
    fun _ _ hy hy' h h' ↦ sigmaOneRate_le_of_mem_uIcc hd hy hy' (Set.mem_uIcc_of_le h h'),
    fun _ _ hy hy' h h' ↦ sigmaOneRate_le_of_mem_uIcc hd hy' hy (Set.mem_uIcc_of_ge h h'),
    fun _ hx h ↦ sigmaOneRate_eq_quadratic hd hx h,
    fun _ hq ↦ ⟨sigmaOneLegendre_le hd hq.le, sigmaOneLegendre_eq_iff hd hq⟩⟩

end

end ScalarMultifractal
