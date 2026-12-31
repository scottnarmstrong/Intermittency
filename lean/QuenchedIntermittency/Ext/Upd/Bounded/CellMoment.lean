module

public import QuenchedIntermittency.Frozen.Defs.IsBoundedShell
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import QuenchedIntermittency.Frozen.Defs.annulusError
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Exponents.Second.Det
import QuenchedIntermittency.Ext.Upd.Annulus.Estimates
import QuenchedIntermittency.Ext.Upd.Annulus.Law
import QuenchedIntermittency.Ext.Upd.Bounded.BadScaleMoment
import QuenchedIntermittency.Ext.Upd.Bounded.InteriorMoment
import QuenchedIntermittency.Ext.Upd.Bounded.ThirdFactor
import QuenchedIntermittency.Ext.Upd.Excess.OneCell

/-! # The moment of one cell for bounded shells

The three factors of (e.b.holder) on a common intensity range
(`sections/10-bounded.tex:121-155`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- `{x < W.toReal} ⊆ {x < W}` for `x ≥ 0`, also where `W = ∞` (there `W.toReal = 0`). -/
theorem setOf_lt_toReal_subset {Ω : Type*} (W : Ω → ℝ≥0∞) {x : ℝ} (hx : 0 ≤ x) :
    {ω | x < (W ω).toReal} ⊆ {ω | ENNReal.ofReal x < W ω} := fun _ hω ↦
  (ENNReal.ofReal_lt_iff_lt_toReal hx (ENNReal.toReal_pos_iff.1 (hx.trans_lt hω)).2.ne).2 hω

/-- The three exponential rates add up to one multiple of `X = M Λ log(2+Λ)` per scale; what is left
does not depend on the number `N` of scales. -/
private theorem three_factors_le {c C₂ Cs D K₁ g Λ M L N R r i T : ℝ} (hc : 0 < c) (hC₂ : 0 < C₂)
    (hCs : 0 < Cs) (hD : 0 < D) (hK₁ : 0 ≤ K₁) (hg : 0 < g) (hg₁ : g ≤ 1) (hΛ : 1 ≤ Λ) (hM : 1 ≤ M)
    (hL : 1 ≤ L) (hN : 0 ≤ N) (hNR : N ≤ R) (hr : 1 ≤ r) (hi : 0 ≤ i) (hT : T = 3 * c * (Λ * g⁻¹)) :
    K₁ + 7 * Real.exp (T + T * (Cs * g ^ 2 * N)) +
        Real.exp (T * (N * (C₂ * M * g)) + D * (M * Λ * L) / r * (N + i)) ≤
      (K₁ + 7 * Real.exp T + Real.exp (D * (M * Λ * L) * i)) *
        Real.exp ((3 * c * Cs + 3 * c * C₂ + D) * M * Λ * L * R) := by
  let X := M * Λ * L
  have hX : 0 < X := by positivity
  have hMX : M * Λ ≤ X := le_mul_of_one_le_right (by positivity) hL
  have hΛX : Λ ≤ X := (le_mul_of_one_le_left (by linarith) hM).trans hMX
  let E := (3 * c * Cs + 3 * c * C₂ + D) * M * Λ * L * R
  have hR : 0 ≤ R := hN.trans hNR
  have hE : E = 3 * c * Cs * X * R + 3 * c * C₂ * X * R + D * X * R := by
    simp only [E, X]; ring
  have e₁ : 0 ≤ 3 * c * Cs * X * R := by positivity
  have e₂ : 0 ≤ 3 * c * C₂ * X * R := by positivity
  have e₃ : 0 ≤ D * X * R := by positivity
  have h₂ : T * (Cs * g ^ 2 * N) ≤ 3 * c * Cs * X * R := by
    calc
      _ = 3 * c * Cs * (Λ * g) * N := by rw [hT]; field_simp
      _ ≤ 3 * c * Cs * X * R := by
        gcongr
        exact (mul_le_of_le_one_right (by linarith) hg₁).trans hΛX
  have h₃ : T * (N * (C₂ * M * g)) ≤ 3 * c * C₂ * X * R := by
    calc
      _ = 3 * c * C₂ * (M * Λ) * N := by rw [hT]; field_simp
      _ ≤ _ := by gcongr
  have h₄ : D * X / r * (N + i) ≤ D * X * R + D * X * i := by
    calc
      _ ≤ D * X * (R + i) := by
        gcongr
        exact div_le_self (by positivity) hr
      _ = _ := by ring
  rw [add_mul, add_mul, mul_assoc 7, ← Real.exp_add, ← Real.exp_add]
  change _ ≤ K₁ * Real.exp E + 7 * Real.exp (T + E) + Real.exp (D * X * i + E)
  refine add_le_add (add_le_add ?_ ?_) (Real.exp_le_exp.2 ?_)
  · exact le_mul_of_one_le_right hK₁ (Real.one_le_exp (by rw [hE]; positivity))
  · gcongr
    linarith
  · linarith

/-- The moment `E |𝔹_Q e₁|^p`, `p = Λ γ^{-1/2}`, of every cell of depth `m - n ≥ 4`, from a bound
`exp(D (1+M₀) Λ L)` for the interior factors (`L ≥ 1`). The constant `A` depends only on `d, c*`,
and `C` only on `d, c*, D`; `C'` depends neither on the model nor on the scales. -/
theorem cell_moment_le_of_interior (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ A : ℝ, 0 < A ∧ ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧
      ∀ M0 : ℝ, 0 < M0 → ∀ Λ : ℝ, 1 ≤ Λ → ∀ L : ℝ, 1 ≤ L → ∃ γ₁ : ℝ, 0 < γ₁ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∃ C' : ℝ, 0 < C' ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0) →
        (∀ i : ℤ, ∫⁻ ω, ENNReal.ofReal (Real.exp (A * Λ * γ ^ (-(1 / 2 : ℝ)) *
          min (annulusError M i 0 ω).toReal (Real.sqrt (annulusError M i 0 ω).toReal)))
            ∂M.P.toMeasure ≤
            ENNReal.ofReal (Real.exp (D * ((1 + M0) * Λ * L)))) →
      ∀ (n m : ℤ), n + 4 ≤ m → ∀ y : Fin d → ℤ, y ∈ cellIndex d n (m - 2) →
        ∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm (matVecMul
            (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)
              (Pi.single (⟨0, by omega⟩ : Fin d) 1)) ^ (Λ * γ ^ (-(1 / 2 : ℝ)))) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C' * Real.exp (C * (1 + M0) * Λ * L * ((m - n : ℤ) : ℝ))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Cd, hCd, hone⟩ := bounded_shell_one_cell_estimate d hd
  obtain ⟨S, C₂, Cs, cs, Cq, hS, hC₂, hCs, hcs, hone⟩ := hone cstar hcstar
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hann⟩ := cell_and_annulus_estimates d hd cstar hcstar
  let r := ⌈Real.logb 3 (9 * Real.sqrt d + 6)⌉.toNat
  have hr : 0 < r := by
    rw [Int.lt_toNat, Nat.cast_zero, Int.ceil_pos]
    exact Real.logb_pos (by norm_num) (by linarith [Real.sqrt_nonneg (d : ℝ)])
  have hrz : (r : ℤ) = ⌈Real.logb 3 (9 * Real.sqrt d + 6)⌉ := by omega
  let q : ℝ := 3 ^ (-(1 / 128 : ℝ))
  have hq : 0 < q := by positivity
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hqpow (i : ℕ) : (3 : ℝ) ^ (-(1 / 64 : ℝ) * i) = (q ^ 2) ^ i := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, ← Real.rpow_natCast q 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  let G := max C₂ (Real.sqrt (S * C₂)) / (1 - q)
  have hG : 0 < G := div_pos (hC₂.trans_le (le_max_left _ _)) (by linarith)
  refine ⟨r * 3 * Cd * G, by positivity, fun D hD ↦
    ⟨3 * Cd * Cs + 3 * Cd * C₂ + D, by positivity, fun M0 hM0 Λ hΛ L hL ↦ ?_⟩⟩
  obtain ⟨g₁, hg₁, hone⟩ := hone M0 hM0
  obtain ⟨g₂, hg₂, hann⟩ := hann M0 hM0
  let δ := cs / (12 * Cd * Λ)
  have hδ : 0 < δ := by positivity
  refine ⟨min (min g₁ g₂) (min 1 (δ ^ 2)), by positivity, fun γ hγ hγ₁ ↦ ?_⟩
  obtain ⟨⟨h₁, h₂⟩, h₄, h₅⟩ : (γ ≤ g₁ ∧ γ ≤ g₂) ∧ γ ≤ 1 ∧ γ ≤ δ ^ 2 := by
    simpa only [le_min_iff] using hγ₁
  let g := Real.sqrt γ
  have hg : 0 < g := Real.sqrt_pos.2 hγ
  have hgsq : g ^ 2 = γ := Real.sq_sqrt hγ.le
  have hgone : g ≤ 1 := Real.sqrt_le_one.2 h₄
  have hginv : γ ^ (-(1 / 2 : ℝ)) = g⁻¹ := by rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow]
  let p := Λ * γ ^ (-(1 / 2 : ℝ))
  have hpg : p = Λ * g⁻¹ := by simp only [p, hginv]
  have hp : 1 ≤ p := by
    rw [hpg]
    exact one_le_mul_of_one_le_of_one_le hΛ ((one_le_inv₀ hg).2 hgone)
  let T := 3 * Cd * p
  have hT : 0 < T := by positivity
  let X := (1 + M0) * Λ * L
  have hX : 0 < X := by positivity
  refine ⟨Cd ^ p * (|Cq (3 * p)| + 7 * Real.exp T + Real.exp (D * X * (1 - q)⁻¹)),
    by positivity, ?_⟩
  intro M hM hrot hbd hint n m hnm y hy
  obtain ⟨Z, B, ε, hZ, hB, _, hpos, hgrad, hmom, htail, hε'⟩ :=
    hone γ hγ h₁ M hM hrot hbd n m hnm y hy
  obtain ⟨_, _, hlaw, _, hW, hind⟩ := hann γ hγ h₂ M hM hrot hbd
  let N := (m - n - 2).toNat
  have hNz : (N : ℤ) = m - n - 2 := by omega
  have hNr : ((m - n - 2 : ℤ) : ℝ) = N := by rw [← hNz, Int.cast_natCast]
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  rw [hNr] at htail
  have hWfin (i : ℤ) : ∀ᵐ ω ∂M.P.toMeasure, annulusError M i 0 ω ≠ ∞ := by
    have h := ae_lt_top ((measurable_annulusError M i 0).pow_const 2)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hW i).2.2)
    exact h.mono fun ω hω h' ↦ by simp [h'] at hω
  have hfactor (i : ℤ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (r * (T * (G *
      min (annulusError M i 0 ω).toReal (Real.sqrt (annulusError M i 0 ω).toReal)))))
        ∂M.P.toMeasure ≤
        ENNReal.ofReal (Real.exp (D * X)) := by
    refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) (hint i)
    congr 2
    simp only [T, p]
    ring
  have third := lintegral_exp_coefficients_le (μ := M.P.toMeasure) hr
    (fun i ↦ measurable_annulusError M i 0) (fun i ↦ measurable_annulusError M i (latticePt n y))
    (hlaw _) hWfin (fun U hU ↦ hind U fun i hi j hj hij ↦ hrz ▸ hU i hi j hj hij)
    hS.le hC₂.le (B := C₂ * (1 + M0) * g) (by positivity) hq hq₁ hT.le
    (mul_pos hD hX).le hfactor (a := n + 2) (b := m - 1) (N := N) (by omega)
    (ε := ε) (fun j ω ↦ (hpos ω).2.2.2 j) (by simpa only [hqpow] using hε')
  have second := lintegral_exp_badScales_le (μ := M.P.toMeasure) hB hCs hγ hT hN₀ (by
    calc
      _ = 12 * Cd * Λ * g := by simp only [T]; rw [hpg, ← hgsq]; field_simp; ring
      _ ≤ 12 * Cd * Λ * δ := by gcongr; exact (Real.sqrt_le_left hδ.le).2 h₅
      _ = cs := by dsimp only [δ]; field_simp) (fun ω ↦ by
    have h := (hpos ω).2.2.1
    have h' : (B ω : ℤ) ≤ N + 1 := by omega
    exact_mod_cast h') htail
  have hall := lintegral_rpow_le_of_three_factors (μ := M.P.toMeasure) (p := p)
    (fun ω ↦ Book.Ch02.vecNorm_nonneg _) hZ (fun ω ↦ zero_le_one.trans (hpos ω).1)
    (measurable_from_nat.comp hB) hCd (by linarith) (abs_nonneg _) (by positivity)
    (Real.exp_pos _).le hgrad
    ((hmom (3 * p) (by linarith)).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))) second third
  refine hall.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc (Cd ^ p)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← hgsq]
  exact three_factors_le hCd hC₂ hCs hD (abs_nonneg _) hg hgone hΛ (by linarith) hL hN₀.le
    (by rw [← hNr]; exact_mod_cast (by omega : m - n - 2 ≤ m - n)) (by exact_mod_cast hr)
    (inv_nonneg.2 (by linarith)) (by simp only [T, hpg])

/-- The interior factors of bounded shells: Lemma 10.6 in `lintegral_exp_annular_le`. -/
theorem bounded_shell_interior_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {A : ℝ} (hA : 0 < A) :
    ∃ D : ℝ, 0 < D ∧ ∀ M0 : ℝ, 0 < M0 → ∀ Λ : ℝ, 1 ≤ Λ → ∃ γ₁ : ℝ, 0 < γ₁ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0) →
      ∀ i : ℤ, ∫⁻ ω, ENNReal.ofReal (Real.exp (A * Λ * γ ^ (-(1 / 2 : ℝ)) *
          min (annulusError M i 0 ω).toReal (Real.sqrt (annulusError M i 0 ω).toReal)))
            ∂M.P.toMeasure ≤
        ENNReal.ofReal (Real.exp (D * ((1 + M0) * Λ * Real.log (2 + Λ)))) := by
  obtain ⟨_, _, _, _, _, _, ε₁, C₈, C₁₀, c₄, c₅, c₇, C₀, _, _, _, _, _, _, _, _, _, hε, hε₁, hC₈,
    hC₁₀, hc₄, _, hc₅, _, hc₇, hc₇₁, _, hann⟩ := cell_and_annulus_estimates d hd cstar hcstar
  obtain ⟨D, hD, hint⟩ := lintegral_exp_annular_le (C₈ := C₈) hε hε₁ hC₁₀ hc₄ hc₅ hc₇ hc₇₁ hA
  refine ⟨D, hD, fun M0 hM0 Λ hΛ ↦ ?_⟩
  obtain ⟨g₂, hg₂, hann⟩ := hann M0 hM0
  obtain ⟨g₃, hg₃, hint⟩ := hint (1 + M0) (by linarith) Λ hΛ
  refine ⟨min g₂ g₃, lt_min hg₂ hg₃, fun γ hγ hle M hM hrot hbd i ↦ ?_⟩
  obtain ⟨_, _, _, _, hW, _⟩ := hann γ hγ (hle.trans (min_le_left _ _)) M hM hrot hbd
  exact hint γ hγ (hle.trans (min_le_right _ _)) M.P.toMeasure
    (fun ω ↦ (annulusError M i 0 ω).toReal) (measurable_annulusError M i 0).ennreal_toReal
    (fun _ ↦ ENNReal.toReal_nonneg)
    (fun K hK hK' ↦ (measure_mono (setOf_lt_toReal_subset _ (mul_nonneg
      (le_trans (by positivity) hK) (Real.sqrt_nonneg γ)))).trans ((hW i).1 K hK hK'))
    fun u hu ↦ (measure_mono (setOf_lt_toReal_subset _ (hε.le.trans hu))).trans ((hW i).2.1 u hu)

/-- For `Λ ≥ 1` the factor `log (2 + Λ)` is at least `1`. -/
theorem one_le_log_two_add {Λ : ℝ} (hΛ : 1 ≤ Λ) : 1 ≤ Real.log (2 + Λ) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_three]

/-- A bound `P` which follows from interior factors at most `exp(D (1+M₀) Λ L)` holds for all
bounded shells with `L = log (2 + Λ)`; `C` is chosen before `M₀` and `Λ`. -/
theorem exists_bound_of_interior (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {A : ℝ} (hA : 0 < A)
    {P : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ABKModel d → Prop}
    (h : ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧
      ∀ M0 : ℝ, 0 < M0 → ∀ Λ : ℝ, 1 ≤ Λ → ∀ L : ℝ, 1 ≤ L → ∃ γ₁ : ℝ, 0 < γ₁ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∃ C' : ℝ, 0 < C' ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0) →
        (∀ i : ℤ, ∫⁻ ω, ENNReal.ofReal (Real.exp (A * Λ * γ ^ (-(1 / 2 : ℝ)) *
          min (annulusError M i 0 ω).toReal (Real.sqrt (annulusError M i 0 ω).toReal)))
            ∂M.P.toMeasure ≤
            ENNReal.ofReal (Real.exp (D * ((1 + M0) * Λ * L)))) → P C M0 Λ L γ C' M) :
    ∃ C : ℝ, 0 < C ∧ ∀ M0 : ℝ, 0 < M0 → ∀ Λ : ℝ, 1 ≤ Λ → ∃ γ₁ : ℝ, 0 < γ₁ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∃ C' : ℝ, 0 < C' ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0) →
          P C M0 Λ (Real.log (2 + Λ)) γ C' M := by
  obtain ⟨D, hD, hint⟩ := bounded_shell_interior_moment_le d hd cstar hcstar hA
  obtain ⟨C, hC, h⟩ := h D hD
  refine ⟨C, hC, fun M0 hM0 Λ hΛ ↦ ?_⟩
  obtain ⟨g₁, hg₁, h⟩ := h M0 hM0 Λ hΛ _ (one_le_log_two_add hΛ)
  obtain ⟨g₂, hg₂, hint⟩ := hint M0 hM0 Λ hΛ
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun γ hγ hle ↦ ?_⟩
  obtain ⟨C', hC', h⟩ := h γ hγ (hle.trans (min_le_left _ _))
  exact ⟨C', hC', fun M hM hrot hbd ↦
    h M hM hrot hbd (hint γ hγ (hle.trans (min_le_right _ _)) M hM hrot hbd)⟩

/-- The moment `E |𝔹_Q e₁|^p`, `p = Λ γ^{-1/2}`, of every cell of depth `m - n ≥ 4`. The constant
`C` is chosen before `M₀` and `Λ`; `C'` depends neither on the model nor on the scales. -/
theorem bounded_shell_cell_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∀ M0 : ℝ, 0 < M0 → ∀ Λ : ℝ, 1 ≤ Λ → ∃ γ₁ : ℝ, 0 < γ₁ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∃ C' : ℝ, 0 < C' ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0) →
      ∀ (n m : ℤ), n + 4 ≤ m → ∀ y : Fin d → ℤ, y ∈ cellIndex d n (m - 2) →
        ∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm (matVecMul
            (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)
              (Pi.single (⟨0, by omega⟩ : Fin d) 1)) ^ (Λ * γ ^ (-(1 / 2 : ℝ)))) ∂M.P.toMeasure ≤
          ENNReal.ofReal (C' * Real.exp
            (C * (1 + M0) * Λ * Real.log (2 + Λ) * ((m - n : ℤ) : ℝ))) := by
  obtain ⟨A, hA, h⟩ := cell_moment_le_of_interior d hd cstar hcstar
  have : NeZero d := ⟨by omega⟩
  exact exists_bound_of_interior d hd cstar hcstar hA (P := fun C M0 Λ L γ C' M ↦
    ∀ (n m : ℤ), n + 4 ≤ m → ∀ y : Fin d → ℤ, y ∈ cellIndex d n (m - 2) →
      ∫⁻ ω, ENNReal.ofReal (Book.Ch02.vecNorm (matVecMul
          (cubeMatrix M.nu_pos m 0 (cube (latticePt n y) n) ω)
            (Pi.single (⟨0, by omega⟩ : Fin d) 1)) ^ (Λ * γ ^ (-(1 / 2 : ℝ)))) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C' * Real.exp (C * (1 + M0) * Λ * L * ((m - n : ℤ) : ℝ)))) h

end QuenchedIntermittency
