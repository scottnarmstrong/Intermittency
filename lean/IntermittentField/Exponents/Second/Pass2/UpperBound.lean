module

public import IntermittentField.Exponents.Second.Pass2.Lower
import IntermittentField.Inviscid.Limit.Dict

/-!
# Second order, Pass 2: the upper bound for `𝒟_q(N)` (08:260-262)

Integrating `extwo_avg_Y` over the sphere, with the oscillation bound `≤ C_os 𝒮⁰_{2q}(N)` as a hypothesis and
`t = 4(d+1)qN + 1`, gives `𝒟_q(N) ≤ C (N+3)^{24q} 3^{-γqN} 𝒮⁰_{2q}(N)` (`extwo_core_upper`); at `N = 2` the
moment bound `extwo_avgY_lim` replaces the oscillation. The bound before the sphere average, for each unit `ξ`,
is `extwo_core_upper_dir`; `extwo_core_upper` is derived from it.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology IntermittentField.Dimension
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `z ≤ (z/s) S` when `s ≤ S`. -/
theorem extwo_ofReal_le_mul {S : ℝ≥0∞} {z s : ℝ} (hz : 0 ≤ z) (hs : 0 < s) (hS : ENNReal.ofReal s ≤ S) :
    ENNReal.ofReal z ≤ ENNReal.ofReal (z / s) * S := by
  calc ENNReal.ofReal z = ENNReal.ofReal (z / s) * ENNReal.ofReal s := by
        rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hs.ne']
    _ ≤ _ := by gcongr

/-- Assembling the cell bound: `Avg ≤ a Osc + E`, `Osc ≤ Cos S`, `a Cos ≤ P`, `E ≤ Q`, `s ≤ S` give
`Avg ≤ (P + Q/s) S`. -/
theorem extwo_upper_comb {Avg Osc S : ℝ≥0∞} {a Cos E P Q s : ℝ} (ha : 0 ≤ a) (hE : 0 ≤ E)
    (hs : 0 < s) (hP : 0 ≤ P) (hkey : Avg ≤ ENNReal.ofReal a * Osc + ENNReal.ofReal E)
    (hO : Osc ≤ ENNReal.ofReal Cos * S) (f1 : a * Cos ≤ P) (f2 : E ≤ Q) (hS : ENNReal.ofReal s ≤ S) :
    Avg ≤ ENNReal.ofReal (P + Q / s) * S := by
  have hQ : 0 ≤ Q := hE.trans f2
  calc Avg ≤ ENNReal.ofReal a * (ENNReal.ofReal Cos * S) + ENNReal.ofReal E := hkey.trans (by gcongr)
    _ = ENNReal.ofReal (a * Cos) * S + ENNReal.ofReal E := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul ha]
    _ ≤ ENNReal.ofReal P * S + ENNReal.ofReal (Q / s) * S := by
        refine add_le_add (by gcongr) ((ENNReal.ofReal_le_ofReal f2).trans ?_)
        exact extwo_ofReal_le_mul hQ hs hS
    _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add hP (by positivity)]

/-- The exponential error with `t = τN + 1`, `τ = 4(d+1)q`. -/
theorem extwo_err_le {γ q Y Bh t τ : ℝ} {N : ℤ} (d : ℕ) (hq : 0 < q) (hN : 0 ≤ N) (hγ : γ ≤ 1) (hY : 0 < Y)
    (hBh : 0 ≤ Bh) (hτ : τ = 4 * (d + 1) * q) (ht : t = τ * N + 1) :
    ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q) * Bh * Real.sqrt (Y * Real.exp (-t)) ≤
      Bh * Real.sqrt Y * (3 : ℝ) ^ (-(γ * q * N)) := by
  have hN' : (0 : ℝ) ≤ N := by exact_mod_cast hN
  have e1 : Real.sqrt (Y * Real.exp (-t)) = Real.sqrt Y * Real.exp (-(t / 2)) := by
    rw [show Y * Real.exp (-t) = Y * Real.exp (-(t / 2)) ^ 2 by
      rw [← Real.exp_nat_mul]; congr 2; push_cast; ring, Real.sqrt_mul hY.le, Real.sqrt_sq (Real.exp_pos _).le]
  have e2 : Real.exp (2 * d * q * N) * Real.exp (-(t / 2)) ≤ Real.exp (-(2 * q * N)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [ht, hτ]; nlinarith
  calc _ ≤ Real.exp (2 * d * q * N) * Bh * (Real.sqrt Y * Real.exp (-(t / 2))) := by
        rw [e1]; gcongr; exact extwo_vol_le d hN hq.le
    _ = Bh * Real.sqrt Y * (Real.exp (2 * d * q * N) * Real.exp (-(t / 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (e2.trans (extwo_exp_le_three hγ hq.le hN)) (by positivity)

/-- The main term: `(4 C₂ 3^{-γ(N-2)} (Y(1+t)^6)^4)^q Cos ≤ Cos K^q 3^{2q} (N+3)^{24q} 3^{-γqN}`. -/
theorem extwo_main_le {γ q Y C₂ Cos Λ t K2 : ℝ} {N : ℤ} (hq : 0 < q) (hγ : γ ≤ 1) (hN : 2 ≤ N) (hY : 0 < Y)
    (hC₂ : 0 < C₂) (hCos : 0 < Cos) (hΛ : 0 < Λ) (ht : 0 ≤ t) (hu : 1 + t ≤ Λ * ((N : ℝ) + 3))
    (hK2 : K2 = 4 * C₂ * Y ^ 4 * Λ ^ (6 * 4)) :
    (4 * C₂ * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2))) * (Y * (1 + t) ^ 6) ^ 4) ^ q * Cos ≤
      (Cos * K2 ^ q * 3 ^ (2 * q)) * (((N : ℝ) + 3) ^ (24 * q) * (3 : ℝ) ^ (-(γ * q * N))) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < (N : ℝ) + 3 := by linarith
  have hA := extwo_K_le (a := 4 * C₂) (k := 4) (g := -(γ * ((N : ℝ) - 2))) (q := q) (by positivity) hY
    (by linarith) hu hn hq.le
  rw [← hK2] at hA
  have hg : (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2)) * q) ≤ (3 : ℝ) ^ (-(γ * q * N)) * 3 ^ (2 * q) := by
    rw [← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hK20 : 0 < K2 := by rw [hK2]; positivity
  calc _ ≤ K2 ^ q * ((N : ℝ) + 3) ^ (6 * ((4 : ℕ) : ℝ) * q) * (3 : ℝ) ^ (-(γ * ((N : ℝ) - 2)) * q) * Cos := by
        gcongr
    _ ≤ K2 ^ q * ((N : ℝ) + 3) ^ (6 * ((4 : ℕ) : ℝ) * q) * ((3 : ℝ) ^ (-(γ * q * N)) * 3 ^ (2 * q)) * Cos := by
        gcongr
    _ = _ := by push_cast; ring_nf

/-- The case `N = 2`: `𝒟 ≤ ⨍ E ≤ Bk · B₁`. -/
theorem extwo_two_le {γ q B1h s W : ℝ} (d : ℕ) {N : ℤ} (hN : (N : ℝ) = 2) (hq : 0 < q) (hγ : γ ≤ 1)
    (hB1 : 0 ≤ B1h) (hs : 0 < s) (hW : (3 : ℝ) ^ (-(γ * q * N)) ≤ W) :
    ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q * B1h) / s ≤
      Real.exp (4 * d * q) * Real.exp (4 * q) * B1h / s * W := by
  have hN0 : 0 ≤ N := by
    have : (0 : ℝ) ≤ N := by rw [hN]; norm_num
    exact_mod_cast this
  have h1 := extwo_vol_le (q := q) d hN0 hq.le
  rw [hN] at h1 hW
  have h2 := extwo_exp_le_three hγ hq.le hN0
  rw [hN, show 2 * q * 2 = 4 * q by ring] at h2
  have h3 : Real.exp (-(4 * q)) ≤ W := h2.trans hW
  have h4 : Real.exp (4 * q) * Real.exp (-(4 * q)) = 1 := by rw [← Real.exp_add]; simp
  calc ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q * B1h) / s ≤ Real.exp (2 * d * q * 2) * B1h / s := by
        gcongr
    _ = Real.exp (4 * d * q) * (Real.exp (4 * q) * Real.exp (-(4 * q))) * B1h / s := by
        rw [h4]; ring_nf
    _ ≤ _ := by
        rw [show Real.exp (4 * d * q) * (Real.exp (4 * q) * Real.exp (-(4 * q))) * B1h / s =
          Real.exp (4 * d * q) * Real.exp (4 * q) * B1h / s * Real.exp (-(4 * q)) by ring]
        gcongr

/-- **Upper bound, one direction.** `⨍_Q 𝔼 (ξ·𝕐_Q ξ)^q ≤ C (N+3)^{24q} 3^{-γqN} 𝒮⁰_{2q}(N)` for every unit `ξ`,
given the oscillation bound; at `N = 2` the moment bound `extwo_avgY_lim` replaces the oscillation. -/
theorem extwo_core_upper_dir (d : ℕ) [NeZero d]
    (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ q : ℝ, 1 ≤ q → ∀ Cos : ℝ, 0 < Cos → ∃ C : ℝ, 0 < C ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ e' : Vec d, vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        ENNReal.ofReal ((3 / 4 : ℝ) ^ (2 * q)) ≤ inviscidStructureFn M e' (2 * q) N hN ∧
          inviscidStructureFn M e' (2 * q) N hN < ⊤) →
      (∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 → ∀ (N : ℤ) (hN : 3 ≤ N),
        ∫⁻ ω, ENNReal.ofReal (∑ m ∈ (finite_cellIndex d (-N) (0 - 2)).toFinset,
          (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹ * cubeOscillation (cube (latticePt (-N) m) (-N + 2))
            (-N + 2) (inviscidSolution 0 ξ ω) ^ (2 * q)) ∂M.P.toMeasure ≤
          ENNReal.ofReal Cos * inviscidStructureFn M e' (2 * q) N (by omega)) →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        extwoAvgY M μ N q ξ ≤
          ENNReal.ofReal (C * ((N : ℝ) + 3) ^ (24 * q) * (3 : ℝ) ^ (-(γ * q * N))) *
            inviscidStructureFn M e' (2 * q) N hN := by
  obtain ⟨γa, C₂, Y, ha, hC₂, hY0, HY⟩ := extwo_avg_Y d hd cstar hc
  obtain ⟨γl, hl, HLm⟩ := extwo_avgY_lim d hd cstar hc
  refine ⟨min (min γa γl) 1, lt_min (lt_min ha hl) one_pos, fun γ hγ hle q hq Cos hCos ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle4⟩ := hle
  have hq0 : 0 < q := by linarith
  obtain ⟨B, hBt, HYB⟩ := HY γ hγ hle1 q hq
  obtain ⟨B1, hB1t, HL1⟩ := HLm γ hγ hle2 q hq
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, s0 = (3 / 4 : ℝ) ^ (2 * q) := ⟨_, rfl⟩
  have hs00 : 0 < s0 := hs0 ▸ Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 4 * (d + 1) * q := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 2 + τ := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = 4 * C₂ * Y ^ 4 * Λ ^ (6 * 4) := ⟨_, rfl⟩
  have hK20 : 0 < K2 := by rw [hK2]; positivity
  obtain ⟨Bh, hBh⟩ : ∃ Bh : ℝ, Bh = B.toReal ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hBh0 : 0 ≤ Bh := hBh ▸ Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hBB : B ^ (1 / 2 : ℝ) = ENNReal.ofReal Bh := by
    rw [hBh, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hBt.ne]
  obtain ⟨B1h, hB1h⟩ : ∃ B1h : ℝ, B1h = B1.toReal := ⟨_, rfl⟩
  have hB1h0 : 0 ≤ B1h := hB1h ▸ ENNReal.toReal_nonneg
  have hB1B : B1 = ENNReal.ofReal B1h := by rw [hB1h, ENNReal.ofReal_toReal hB1t.ne]
  refine ⟨Cos * K2 ^ q * 3 ^ (2 * q) + Bh * Real.sqrt Y / s0 + Real.exp (4 * d * q) * Real.exp (4 * q) * B1h / s0,
    by positivity, fun M hM hrot hS hosc μ hμ e' he ξ hξ N hN ↦ ?_⟩
  have := ivlim_neBot
  have hN0 : (0 : ℝ) ≤ N := by exact_mod_cast (by omega : 0 ≤ N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < (N : ℝ) + 3 := by linarith
  obtain ⟨hS1, hS2⟩ := hS e' he N hN
  have hn1 : 1 ≤ ((N : ℝ) + 3) ^ (24 * q) := Real.one_le_rpow (by linarith) (by linarith)
  have h3 : 0 < (3 : ℝ) ^ (-(γ * q * N)) := Real.rpow_pos_of_pos (by norm_num) _
  have hpt : extwoAvgY M μ N q ξ ≤ ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q) * B1 :=
    le_of_tendsto' (HL1 M hM hrot μ hμ _ hξ N hN).1 (HL1 M hM hrot μ hμ _ hξ N hN).2
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ((N : ℝ) + 3) ^ (24 * q) * (3 : ℝ) ^ (-(γ * q * N)) := ⟨_, rfl⟩
  have hW1 : (3 : ℝ) ^ (-(γ * q * N)) ≤ W := by rw [hW]; nlinarith
  have hW0 : 0 < W := hW ▸ by positivity
  rw [mul_assoc, ← hW]
  by_cases h3N : 3 ≤ N
  · obtain ⟨t, ht⟩ : ∃ t : ℝ, t = τ * N + 1 := ⟨_, rfl⟩
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast h3N
    have ht1 : 1 ≤ t := by rw [ht]; nlinarith
    have hu : 1 + t ≤ Λ * ((N : ℝ) + 3) := by rw [ht, hΛ]; nlinarith
    have f1 := extwo_main_le hq0 hle4 hN hY0 hC₂ hCos hΛ0 (by linarith) hu hK2
    have f2 := extwo_err_le (Y := Y) (Bh := Bh) d hq0 (by omega) hle4 hY0 hBh0 hτ ht
    rw [← hW] at f1
    have hkey := HYB M hM hrot μ hμ _ hξ N h3N t ht1
    rw [hBB, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hkey
    have := extwo_upper_comb (P := (Cos * K2 ^ q * 3 ^ (2 * q)) * W) (Q := Bh * Real.sqrt Y * W)
      (by positivity) (by positivity) hs00 (by positivity) hkey
      (hosc e' _ he hξ N h3N) f1
      (f2.trans (by rw [hW]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))) (hs0 ▸ hS1)
    rw [show (Cos * K2 ^ q * 3 ^ (2 * q)) * W + Bh * Real.sqrt Y * W / s0 =
      (Cos * K2 ^ q * 3 ^ (2 * q) + Bh * Real.sqrt Y / s0) * W by ring] at this
    refine this.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hW0.le
  · have hN2e : (N : ℝ) = 2 := by exact_mod_cast (show N = 2 by omega)
    have hB1' : extwoAvgY M μ N q ξ ≤ ENNReal.ofReal ((((3 : ℝ) ^ (-N)) ^ d)⁻¹ ^ q * B1h) := by
      refine hpt.trans (le_of_eq ?_)
      rw [hB1B, ← ENNReal.ofReal_mul (by positivity)]
    refine hB1'.trans ((extwo_ofReal_le_mul (by positivity) hs00 (hs0 ▸ hS1)).trans ?_)
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    exact (extwo_two_le d hN2e hq0 hle4 hB1h0 hs00 hW1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hW0.le)

/-- **Upper bound.** `𝒟_q(N) < ⊤` and `𝒟_q(N) ≤ C (N+3)^{24q} 3^{-γqN} 𝒮⁰_{2q}(N)`, given the oscillation bound. -/
theorem extwo_core_upper (d : ℕ) [NeZero d]
    (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ q : ℝ, 1 ≤ q → ∀ Cos : ℝ, 0 < Cos → ∃ C : ℝ, 0 < C ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ e' : Vec d, vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N),
        ENNReal.ofReal ((3 / 4 : ℝ) ^ (2 * q)) ≤ inviscidStructureFn M e' (2 * q) N hN ∧
          inviscidStructureFn M e' (2 * q) N hN < ⊤) →
      (∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 → ∀ (N : ℤ) (hN : 3 ≤ N),
        ∫⁻ ω, ENNReal.ofReal (∑ m ∈ (finite_cellIndex d (-N) (0 - 2)).toFinset,
          (Nat.card (cellIndex d (-N) (0 - 2)) : ℝ)⁻¹ * cubeOscillation (cube (latticePt (-N) m) (-N + 2))
            (-N + 2) (inviscidSolution 0 ξ ω) ^ (2 * q)) ∂M.P.toMeasure ≤
          ENNReal.ofReal Cos * inviscidStructureFn M e' (2 * q) N (by omega)) →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ (N : ℤ) (hN : 2 ≤ N), dissipationMoment M μ q N hN < ⊤ ∧
        dissipationMoment M μ q N hN ≤
          ENNReal.ofReal (C * ((N : ℝ) + 3) ^ (24 * q) * (3 : ℝ) ^ (-(γ * q * N))) *
            inviscidStructureFn M e' (2 * q) N hN := by
  obtain ⟨γa, ha, HD⟩ := extwo_core_upper_dir d hd cstar hc
  obtain ⟨γi, hi, HIY⟩ := extwo_integ_Y d hd cstar hc
  refine ⟨min γa γi, lt_min ha hi, fun γ hγ hle q hq Cos hCos ↦ ?_⟩
  obtain ⟨C, hC, HC⟩ := HD γ hγ (hle.trans (min_le_left _ _)) q hq Cos hCos
  refine ⟨C, hC, fun M hM hrot hS hosc μ hμ e' he N hN ↦ ?_⟩
  have hσ := isProbabilityMeasure_sphereProb (d := d) (by omega)
  have hD : dissipationMoment M μ q N hN = ∫⁻ ζ, extwoAvgY M μ N q (WithLp.ofLp ζ.1) ∂sphereProb d :=
    HIY γ hγ (hle.trans (min_le_right _ _)) M hM hrot μ hμ N hN q hq
  have hup : dissipationMoment M μ q N hN ≤ ENNReal.ofReal (C * ((N : ℝ) + 3) ^ (24 * q) * (3 : ℝ) ^ (-(γ * q * N))) *
      inviscidStructureFn M e' (2 * q) N hN := by
    rw [hD]
    refine (lintegral_mono fun ζ ↦ HC M hM hrot hS hosc μ hμ e' he _ (extwo_vecNorm_sphere ζ) N hN).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  exact ⟨hup.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hS e' he N hN).2), hup⟩

end IntermittentField
