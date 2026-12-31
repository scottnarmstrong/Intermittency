module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! A quadratic recursion with a shift forces exponential decay of every order
(`12-spectra.tex:90`). All constants depend only on the constants of the recursion. -/

public section

open Filter Topology

namespace MatrixChaos.Spectra

variable {C : ℝ → ℝ} {D : ℝ}

private theorem exists_small_value (u₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ U : ℝ, ∀ ψ : ℝ → ℝ, Antitone ψ → (∀ u, 0 ≤ ψ u) →
      (∀ q, 0 < q → ∀ m, 0 ≤ m → ∀ u, ψ (u + m + D) ≤ C q * Real.exp (-(q * m)) + ψ u ^ 2) →
      ψ u₀ ≤ 1 - ε → ψ U ≤ 1 / 32 := by
  let δ := ε / 64
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧ C 1 * Real.exp (-(1 * m)) ≤ δ := by
    have h : Tendsto (fun m : ℝ => C 1 * Real.exp (-(1 * m))) atTop (𝓝 (C 1 * 0)) := by
      simp only [one_mul]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.const_mul _
    rw [mul_zero] at h
    obtain ⟨m, h₁, h₂⟩ := ((eventually_ge_atTop (0 : ℝ)).and (h.eventually_le_const hδ)).exists
    exact ⟨m, h₁, h₂⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / δ)
  refine ⟨u₀ + N * (m + D), fun ψ hψ h0 hrec hu₀ => ?_⟩
  have hk (k : ℕ) : ψ (u₀ + k * (m + D)) ≤ max (1 / 32) (1 - ε - k * δ) := by
    induction k with
    | zero => simpa using Or.inr hu₀
    | succ k ih =>
      have h := (hrec 1 one_pos m hm0 (u₀ + k * (m + D))).trans (add_le_add hm le_rfl)
      rw [show u₀ + ((k + 1 : ℕ) : ℝ) * (m + D) = u₀ + k * (m + D) + m + D by push_cast; ring]
      refine h.trans ?_
      let x := ψ (u₀ + k * (m + D))
      change δ + x ^ 2 ≤ _
      have hx0 : 0 ≤ x := h0 _
      have hkδ : 0 ≤ k * δ := by positivity
      rcases le_or_gt x (1 / 32) with hx | hx
      · refine le_max_of_le_left ?_
        have : x ^ 2 ≤ 1 / 32 * (1 / 32) := by nlinarith
        dsimp only [δ]
        linarith
      · have hx' : x ≤ 1 - ε - k * δ := (le_max_iff.1 ih).resolve_left hx.not_ge
        refine le_max_of_le_right ?_
        have : (1 / 32) * ε ≤ x * (1 - x) := by
          have h₁ : ε ≤ 1 - x := by linarith
          nlinarith
        push_cast
        have hδε : ε = 64 * δ := by dsimp only [δ]; ring
        nlinarith
  refine (hk N).trans (max_le le_rfl ?_)
  have : 1 ≤ N * δ := (div_le_iff₀ hδ).1 hN
  linarith

private theorem exists_base_decay (hC : ∀ q, 0 ≤ C q) (U : ℝ) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧ ∀ ψ : ℝ → ℝ, Antitone ψ → (∀ u, 0 ≤ ψ u) → (∀ u, ψ u ≤ 1) →
      (∀ q, 0 < q → ∀ m, 0 ≤ m → ∀ u, ψ (u + m + D) ≤ C q * Real.exp (-(q * m)) + ψ u ^ 2) →
      ψ U ≤ 1 / 32 → ∀ u, 0 ≤ u → ψ u ≤ K * Real.exp (-(a * u)) := by
  obtain ⟨V, hVU, hVD, hV1, hV⟩ : ∃ V : ℝ, U ≤ V ∧ 2 * D ≤ V ∧ 1 ≤ V ∧
      ∀ v, V ≤ v → C 1 * Real.exp (-(v / 4)) ≤ 1 / 4 := by
    have h : Tendsto (fun v : ℝ => C 1 * Real.exp (-(v / 4))) atTop (𝓝 (C 1 * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_div_const (by norm_num))).const_mul _
    rw [mul_zero] at h
    obtain ⟨V, hV⟩ := eventually_atTop.1 (h.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4))
    refine ⟨max U (max (2 * D) (max 1 V)), le_max_left _ _, ?_, ?_, fun v hv => hV v ?_⟩
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hv
  have hV0 : 0 < V := one_pos.trans_le hV1
  let a := 1 / (8 * V)
  have ha : 0 < a := by positivity
  have ha8 : a ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have haV : a * V = 1 / 8 := by dsimp only [a]; field_simp
  refine ⟨a / 2, Real.exp (a / 2 * V), by positivity, Real.exp_pos _,
    fun ψ hψ h0 h1 hrec hψU u hu => ?_⟩
  have hk (k : ℕ) : ψ (2 ^ k * V) ≤ 1 / 2 * Real.exp (-(a * (2 ^ k * V))) := by
    induction k with
    | zero =>
      rw [pow_zero, one_mul, haV]
      refine (hψ hVU).trans (hψU.trans ?_)
      have := Real.add_one_le_exp (-(1 / 8 : ℝ))
      linarith
    | succ k ih =>
      let v := 2 ^ k * V
      have hvV : V ≤ v := le_mul_of_one_le_left hV0.le (one_le_pow₀ (by norm_num))
      have h := hrec 1 one_pos (v - D) (by linarith) v
      rw [show v + (v - D) + D = 2 ^ (k + 1) * V by dsimp only [v]; ring] at h
      refine h.trans ?_
      have hsq : ψ v ^ 2 ≤ 1 / 4 * Real.exp (-(a * (2 * v))) := by
        calc
          ψ v ^ 2 ≤ (1 / 2 * Real.exp (-(a * v))) ^ 2 := pow_le_pow_left₀ (h0 v) ih 2
          _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      have herr : C 1 * Real.exp (-(1 * (v - D))) ≤ 1 / 4 * Real.exp (-(a * (2 * v))) := by
        calc
          _ ≤ C 1 * Real.exp (-(v / 4) + -(a * (2 * v))) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hC 1)
            nlinarith [mul_le_mul_of_nonneg_right ha8 (hV0.le.trans hvV)]
          _ = C 1 * Real.exp (-(v / 4)) * Real.exp (-(a * (2 * v))) := by
            rw [Real.exp_add, mul_assoc]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hV v hvV) (Real.exp_nonneg _)
      rw [show a * (2 ^ (k + 1) * V) = a * (2 * v) by dsimp only [v]; ring]
      linarith
  rw [← Real.exp_add]
  rcases lt_or_ge u V with huV | huV
  · refine (h1 u).trans (Real.one_le_exp ?_)
    nlinarith
  · obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near ((one_le_div hV0).2 huV) (by norm_num : (1 : ℝ) < 2)
    rw [le_div_iff₀ hV0] at hk₁
    rw [div_lt_iff₀ hV0, pow_succ] at hk₂
    refine (hψ hk₁).trans ((hk k).trans ?_)
    refine (mul_le_of_le_one_left (Real.exp_nonneg _) (by norm_num)).trans (Real.exp_le_exp.2 ?_)
    nlinarith

private theorem improve_decay (hC : ∀ q, 0 ≤ C q) {a K : ℝ} (ha : 0 < a)
    (hK : 0 < K) :
    ∃ K' : ℝ, 0 < K' ∧ ∀ ψ : ℝ → ℝ, (∀ u, 0 ≤ ψ u) → (∀ u, ψ u ≤ 1) →
      (∀ q, 0 < q → ∀ m, 0 ≤ m → ∀ u, ψ (u + m + D) ≤ C q * Real.exp (-(q * m)) + ψ u ^ 2) →
      (∀ u, 0 ≤ u → ψ u ≤ K * Real.exp (-(a * u))) →
      ∀ u, 0 ≤ u → ψ u ≤ K' * Real.exp (-(3 / 2 * a * u)) := by
  let B := Real.exp (3 / 2 * a * D)
  have hB : 0 < B := Real.exp_pos _
  refine ⟨(C (6 * a) + K ^ 2 + 1) * B, by have := hC (6 * a); positivity,
    fun ψ h0 h1 hrec h u hu => ?_⟩
  have hC6 := hC (6 * a)
  rw [mul_assoc, ← Real.exp_add]
  rcases lt_or_ge u D with huD | huD
  · refine (h1 u).trans ?_
    have h₁ : 1 ≤ Real.exp (3 / 2 * a * D + -(3 / 2 * a * u)) := Real.one_le_exp (by nlinarith)
    nlinarith [sq_nonneg K]
  · let e := Real.exp (3 / 2 * a * D + -(3 / 2 * a * u))
    have hr := hrec (6 * a) (by positivity) ((u - D) / 4) (by linarith) (3 / 4 * (u - D))
    rw [show 3 / 4 * (u - D) + (u - D) / 4 + D = u by ring] at hr
    have he₁ : Real.exp (-(6 * a * ((u - D) / 4))) = e := by
      dsimp only [e]
      congr 1
      ring
    have he₂ : ψ (3 / 4 * (u - D)) ^ 2 ≤ K ^ 2 * e := by
      calc
        _ ≤ (K * Real.exp (-(a * (3 / 4 * (u - D))))) ^ 2 :=
          pow_le_pow_left₀ (h0 _) (h _ (by linarith)) 2
        _ = _ := by
          rw [mul_pow, ← Real.exp_nat_mul]
          dsimp only [e]
          congr 2
          push_cast
          ring
    rw [he₁] at hr
    have he0 : 0 < e := Real.exp_pos _
    change ψ u ≤ (C (6 * a) + K ^ 2 + 1) * e
    nlinarith

/-- A nonincreasing function with values in `[0, 1]`, not close to `1` at one point, for which
`ψ(u + m + D) ≤ C_q e^{-qm} + ψ(u)²`, decays exponentially at every rate, with a constant
which depends only on the constants of the recursion. -/
theorem exists_exp_decay_of_recursion (hC : ∀ q, 0 ≤ C q) (u₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (p : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ψ : ℝ → ℝ, Antitone ψ → (∀ u, 0 ≤ ψ u) → (∀ u, ψ u ≤ 1) →
      (∀ q, 0 < q → ∀ m, 0 ≤ m → ∀ u, ψ (u + m + D) ≤ C q * Real.exp (-(q * m)) + ψ u ^ 2) →
      ψ u₀ ≤ 1 - ε → ∀ u, 0 ≤ u → ψ u ≤ K * Real.exp (-(p * u)) := by
  obtain ⟨U, hsmall⟩ := exists_small_value (C := C) (D := D) u₀ hε hε1
  obtain ⟨a, K, ha, hK, hbase⟩ := exists_base_decay (D := D) hC U
  have hn (n : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ ψ : ℝ → ℝ, Antitone ψ → (∀ u, 0 ≤ ψ u) → (∀ u, ψ u ≤ 1) →
      (∀ q, 0 < q → ∀ m, 0 ≤ m → ∀ u, ψ (u + m + D) ≤ C q * Real.exp (-(q * m)) + ψ u ^ 2) →
      ψ u₀ ≤ 1 - ε → ∀ u, 0 ≤ u → ψ u ≤ K * Real.exp (-((3 / 2) ^ n * a * u)) := by
    induction n with
    | zero =>
      refine ⟨K, hK, fun ψ hψ h0 h1 hrec hu₀ => ?_⟩
      simpa only [pow_zero, one_mul] using hbase ψ hψ h0 h1 hrec (hsmall ψ hψ h0 hrec hu₀)
    | succ n ih =>
      obtain ⟨K₁, hK₁, h⟩ := ih
      obtain ⟨K₂, hK₂, h'⟩ := improve_decay (D := D) hC (by positivity : 0 < (3 / 2 : ℝ) ^ n * a) hK₁
      refine ⟨K₂, hK₂, fun ψ hψ h0 h1 hrec hu₀ u hu => ?_⟩
      have := h' ψ h0 h1 hrec (h ψ hψ h0 h1 hrec hu₀) u hu
      rwa [show (3 / 2 : ℝ) * ((3 / 2) ^ n * a) = (3 / 2) ^ (n + 1) * a by ring] at this
  obtain ⟨n, hna⟩ := pow_unbounded_of_one_lt (p / a) (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨K', hK', h⟩ := hn n
  refine ⟨K', hK', fun ψ hψ h0 h1 hrec hu₀ u hu => (h ψ hψ h0 h1 hrec hu₀ u hu).trans ?_⟩
  have : p ≤ (3 / 2) ^ n * a := ((div_lt_iff₀ ha).1 hna).le
  gcongr

end MatrixChaos.Spectra
