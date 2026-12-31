module

public import LagrangianIntermittency.Frozen.Defs.lagExpect
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.cube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
import LagrangianIntermittency.PathLaw.Tight.Exit
import LagrangianIntermittency.PathLaw.Tight.Increment
import LagrangianIntermittency.PathLaw.Moments.Compare
import LagrangianIntermittency.PathLaw.Moments.Scale
import LagrangianIntermittency.Process.Quadratic.Dissipation
import LagrangianIntermittency.Paths.Measurable.Observables
import IntermittentField.Heights.Profile
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Inviscid.Bridge.Cutoff
import LagrangianIntermittency.Frozen.exit_estimate

/-! # Lemma 14.1(b): the modulus of continuity of `Ã`

`sections/11-law.tex:37-40` (e.law.tight) and proof `:51-55`. Along a sequence of shell models with
`γ_N → 0`, `m_N − n_N → ∞`, `ϱ_{n_N+2} ≤ R` and `H_{m_N}(n_N) → λ`, the rescaled dissipation
`Ã_s = 3^{-2n} A_{sτ_n}` satisfies, for every `ε > 0`,
`lim_{δ ↓ 0} limsup ℙ[sup_{s,s' ∈ [0,t₀], |s−s'| ≤ δ} |Ã_s − Ã_{s'}| > ε] = 0`.

The times are `δ = 3^{-2k}/2`, so that `δτ_n ≤ τ_{n−k}`, and Corollary 3.3(a) is used at the scale
`n − k` with the ceiling `2R`. -/

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal

namespace LagrangianIntermittency.PathLaw

variable {d : ℕ}

/-- Two times of `[0,T]` at distance at most `δ` lie in two adjacent intervals of length `δ`: if a
nondecreasing function of the physical time moves by more than `ε` between `sτ` and `s'τ`, it
moves by more than `ε/2` over one of the first `⌊T/δ⌋ + 2` intervals of length `δτ`. -/
private theorem lllaw2_exists_adjacent {f : ℝ≥0 → ℝ} (hf : Monotone f) {δ τ T ε s s' : ℝ}
    (hδ : 0 < δ) (hτ : 0 ≤ τ) (hs : s ∈ Icc 0 T) (hs' : s' ∈ Icc 0 T) (hss : |s - s'| ≤ δ)
    (h : ε < |f (s * τ).toNNReal - f (s' * τ).toNNReal|) :
    ∃ i < ⌊T / δ⌋₊ + 2,
      ε / 2 < f (((i : ℝ≥0) + 1) * (δ * τ).toNNReal) - f ((i : ℝ≥0) * (δ * τ).toNNReal) := by
  wlog hle : s ≤ s' generalizing s s'
  · exact this hs' hs (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (le_of_not_ge hle)
  set i : ℕ := ⌊s / δ⌋₊ with hi
  set u : ℝ≥0 := (δ * τ).toNNReal with hu
  have hui (k : ℕ) : (k : ℝ≥0) * u = ((k : ℝ) * δ * τ).toNNReal := by
    rw [hu, ← Real.toNNReal_natCast, ← Real.toNNReal_mul (Nat.cast_nonneg k), mul_assoc]
  have hi1 : (i : ℝ) * δ ≤ s := by
    have := Nat.floor_le (div_nonneg hs.1 hδ.le)
    rwa [← hi, le_div_iff₀ hδ] at this
  have hi2 : s < ((i : ℝ) + 1) * δ := by
    have := Nat.lt_floor_add_one (s / δ)
    rwa [← hi, div_lt_iff₀ hδ] at this
  have hs'2 : s' ≤ ((i : ℝ) + 2) * δ := by
    have := (abs_le.1 hss).1
    linarith
  have h0 : (i : ℝ≥0) * u ≤ (s * τ).toNNReal := by
    rw [hui]
    exact Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right hi1 hτ)
  have h2 : (s' * τ).toNNReal ≤ ((i + 2 : ℕ) : ℝ≥0) * u := by
    rw [hui]
    refine Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right ?_ hτ)
    push_cast
    exact hs'2
  have h1 : (s * τ).toNNReal ≤ (s' * τ).toNNReal :=
    Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right hle hτ)
  have hsum : ε < f (((i + 2 : ℕ) : ℝ≥0) * u) - f ((i : ℝ≥0) * u) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hf h1))] at h
    linarith [hf h0, hf h2]
  have hiT : i ≤ ⌊T / δ⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right hs.2 hδ.le)
  have e1 : (((i + 1 : ℕ) : ℝ≥0)) = (i : ℝ≥0) + 1 := by push_cast; rfl
  have e2 : (((i + 2 : ℕ) : ℝ≥0)) = ((i + 1 : ℕ) : ℝ≥0) + 1 := by push_cast; ring
  by_cases hcase : ε / 2 < f (((i : ℝ≥0) + 1) * u) - f ((i : ℝ≥0) * u)
  · exact ⟨i, by omega, hcase⟩
  refine ⟨i + 1, by omega, ?_⟩
  rw [← e2]
  rw [← e1] at hcase
  linarith

/-- `1 ≤ (4a²/ε²) X²` when `X < ∞` and `ε/2 < a X`. -/
private theorem lllaw2_one_le_mul_sq {a ε : ℝ} (hε : 0 < ε) {X : ℝ≥0∞} (hX : X ≠ ⊤)
    (h : ε / 2 < a * X.toReal) : 1 ≤ ENNReal.ofReal (4 * a ^ 2 / ε ^ 2) * X ^ 2 := by
  have e : X ^ 2 = ENNReal.ofReal (X.toReal ^ 2) := by
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hX]
  rw [e, ← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal,
    div_mul_eq_mul_div, one_le_div (pow_pos hε 2)]
  nlinarith

/-- The choice `δ = 3^{-2k}/2` of the time step. -/
private theorem lllaw2_exists_step {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ k : ℕ, (1 / 9 : ℝ) ^ k / 2 < δ₀ ∧ (1 / 9 : ℝ) ^ k / 2 ≤ 1 / 2 := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ₀ (show (1 / 9 : ℝ) < 1 by norm_num)
  have h1 : (1 / 9 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h0 : 0 < (1 / 9 : ℝ) ^ k := by positivity
  exact ⟨k, by linarith, by linarith⟩

/-- The arithmetic of the final bound: `c K 64 · 2C 3^{4(n−k)} ≤ 6144 C T δ/ε²` with
`c = 4 (3^{-2n})²/ε²`, `K ≤ 3T/δ` and `δ = 3^{-2k}/2`. -/
private theorem lllaw2_arith {C T ε δ K : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hK : K ≤ 3 * T / δ) (k : ℕ) (hδk : δ = (1 / 9 : ℝ) ^ k / 2) (n : ℤ) :
    4 * ((3 : ℝ) ^ (-(2 * n))) ^ 2 / ε ^ 2 * K * 64 *
        (2 * (C * (3 : ℝ) ^ (((n - k : ℤ) : ℝ) * 4))) ≤ 6144 * C * T * δ / ε ^ 2 := by
  have h3 : (3 : ℝ) ^ (((n - k : ℤ) : ℝ) * 4) = ((3 : ℝ) ^ (2 * n)) ^ 2 * (2 * δ) ^ 2 := by
    have h9 : (2 * δ) = ((3 : ℝ) ^ (2 * k : ℕ))⁻¹ := by
      rw [hδk, pow_mul, ← inv_pow]
      norm_num
      ring
    rw [h9, show (((n - k : ℤ) : ℝ) * 4) = ((4 * n - 4 * k : ℤ) : ℝ) by push_cast; ring,
      Real.rpow_intCast, zpow_sub₀ (by norm_num), ← zpow_natCast (3 : ℝ) (2 * k), inv_pow,
      ← zpow_natCast ((3 : ℝ) ^ (2 * n)), ← zpow_natCast ((3 : ℝ) ^ ((2 * k : ℕ) : ℤ)),
      ← zpow_mul, ← zpow_mul, div_eq_mul_inv]
    congr 2
    · push_cast
      ring
    · push_cast
      ring_nf
  have hn : (3 : ℝ) ^ (-(2 * n)) * (3 : ℝ) ^ (2 * n) = 1 := by
    rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
  have e : 4 * ((3 : ℝ) ^ (-(2 * n))) ^ 2 / ε ^ 2 * K * 64 *
      (2 * (C * (3 : ℝ) ^ (((n - k : ℤ) : ℝ) * 4))) = 2048 * C * δ ^ 2 * K / ε ^ 2 := by
    rw [h3]
    linear_combination (2048 * C * δ ^ 2 * K / ε ^ 2 *
      ((3 : ℝ) ^ (-(2 * n)) * (3 : ℝ) ^ (2 * n) + 1)) * hn
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
  have hKδ : K * δ ≤ 3 * T := (le_div_iff₀ hδ).1 hK
  nlinarith [mul_le_mul_of_nonneg_left hKδ (show 0 ≤ 2048 * C * δ by positivity)]

public section

open scoped Classical in
/-- **Lemma 14.1(b)** (e.law.tight, `sections/11-law.tex:37-40`): along a sequence of rotation
invariant shell models with `γ_N → 0`, `m_N − n_N → ∞`, `ϱ_{n_N+2} ≤ R` and `H_{m_N}(n_N) → λ`, for
every `ε, η > 0` there is `δ > 0` such that eventually, for every unit slope `ξ`, the joint
probability that `Ã_s = 3^{-2n} A_{sτ_n}` oscillates by more than `ε` over two times of `[0,t₀]` at
distance at most `δ` is at most `η`. Here `A` is the dissipation of `u_m[ξ]` computed with AZ's
representative `solutionGrad` of `∇u_m[ξ]`, as in Theorem 3.18. -/
theorem lllaw2_tight (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (R : ℝ) (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ)
    (hmn : Tendsto (fun N ↦ m N - n N) atTop atTop)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (t₀ : ℝ) (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    haveI : NeZero d := ⟨by omega⟩
    let Af : ℕ → Vec d → (ℤ → ShellField d) → ContinuousPath (Vec d) → ℝ → ℝ := fun N ξ ω w s ↦
      (3 : ℝ) ^ (-(2 * n N)) * (pathDissipation (cube 0 (m N)) (M N).nu
        (solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) ω)
          (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω (cube_isDomain 0 (m N)).2.1) ξ 0)
        (s * diffusiveTime (M N) (n N)).toNNReal w).toReal
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N in atTop, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      lagExpect (M N) hd (hγ N) (m N) (fun ω w ↦
        if ∃ s ∈ Icc (0 : ℝ) t₀, ∃ s' ∈ Icc (0 : ℝ) t₀, |s - s'| ≤ δ ∧
            ε < |Af N ξ ω w s - Af N ξ ω w s'|
          then 1 else 0) ≤ ENNReal.ofReal η := by
  have : NeZero d := ⟨by omega⟩
  intro Af
  have hc := hcstar.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = max t₀ 1 := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := hT ▸ le_max_right _ _
  obtain ⟨γ₁, C, hγ₁, -, hC0, Hsc⟩ :=
    lllaw1_scale_bound d hd cstar hcstar (2 * R) (lam + 1) 4 (by linarith) (by norm_num)
  obtain ⟨_Cd, -, Hσ⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨γ₀, hγ₀, Hσ'⟩ := Hσ cstar hc
  have hB : 0 < 12288 * (C + 1) * T := by positivity
  obtain ⟨k, hk1, hk2⟩ := lllaw2_exists_step (δ₀ := η * ε ^ 2 / (12288 * (C + 1) * T))
    (by positivity)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (1 / 9 : ℝ) ^ k / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ by positivity
  rw [← hδ] at hk1 hk2
  have hsmall : 6144 * C * T * δ / ε ^ 2 ≤ η / 2 := by
    rw [div_le_iff₀ (pow_pos hε 2)]
    have h1 := (lt_div_iff₀ hB).1 hk1
    nlinarith [mul_nonneg hδ0.le (show 0 ≤ T by linarith)]
  refine ⟨δ, hδ0, ?_⟩
  -- the exit estimate
  have hexit := lllaw2_exit d hd cstar hcstar γ hγ hγ0 M hM hRot m n hmn (T + 1)
  have h1 : ∀ᶠ N in atTop, γ N ≤ min γ₁ γ₀ := hγ0.eventually (ge_mem_nhds (lt_min hγ₁ hγ₀.1))
  have h2 : ∀ᶠ N in atTop, (k : ℤ) + 2 ≤ m N - n N := hmn.eventually_ge_atTop _
  have h3 : ∀ᶠ N in atTop, (3 : ℝ) ^ (2 * γ N * k) ≤ 2 := by
    have h : Tendsto (fun N ↦ (3 : ℝ) ^ (2 * γ N * k)) atTop (𝓝 ((3 : ℝ) ^ (2 * 0 * (k : ℝ)))) :=
      tendsto_const_nhds.rpow ((hγ0.const_mul 2).mul_const (k : ℝ)) (Or.inl (by norm_num))
    rw [mul_zero, zero_mul, Real.rpow_zero] at h
    exact h.eventually (ge_mem_nhds (by norm_num))
  have h4 : ∀ᶠ N in atTop, height (M N).nu (γ N) cstar (m N) (n N - k) ≤ lam + 1 := by
    have h : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N) + γ N * k * Real.log 3)
        atTop (𝓝 (lam + 0 * k * Real.log 3)) :=
      hlim.add ((hγ0.mul_const (k : ℝ)).mul_const _)
    rw [zero_mul, zero_mul, add_zero] at h
    filter_upwards [h.eventually (ge_mem_nhds (show lam < lam + 1 by linarith)), h2] with N hN hN2
    have := (height_sub_mem (ν := (M N).nu) (cstar := cstar) (hγ N).1 hc (m := m N)
      (l := n N - k) (l' := n N) (by omega) (by omega)).2
    push_cast at this
    linarith [show γ N * ((n N : ℝ) - ((n N : ℝ) - k)) * Real.log 3 = γ N * k * Real.log 3 by ring]
  filter_upwards [h1, h2, h3, h4, hexit.eventually (ge_mem_nhds
    (ENNReal.ofReal_pos.2 (half_pos hη)))] with N hN1 hN2 hN3 hN4 hN5 ξ hξ
  have hN1a : γ N ≤ γ₁ := hN1.trans (min_le_left _ _)
  have hN1b : γ N ≤ γ₀ := hN1.trans (min_le_right _ _)
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = diffusiveTime (M N) (n N) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := hτ ▸ div_pos (zpow_pos (by norm_num) _) (Annealed.sigmaBar (M N) _).2
  obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, u = (δ * τ).toNNReal := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊T / δ⌋₊ + 2 := ⟨_, rfl⟩
  have hKT : (K : ℝ) ≤ 3 * T / δ := by
    have h5 := Nat.floor_le (div_nonneg (show 0 ≤ T by linarith) hδ0.le)
    have h6 : 2 ≤ 2 * T / δ := by
      rw [le_div_iff₀ hδ0]
      linarith
    have h7 : 3 * T / δ = T / δ + 2 * T / δ := by ring
    rw [hK, h7]
    push_cast
    linarith
  -- the scale `n − k`
  have hϱk : molecularRatio (M N).nu (γ N) cstar (n N - k + 2) ≤ 2 * R := by
    have hν := (M N).nu_pos
    have hγN := (hγ N).1
    have e : molecularRatio (M N).nu (γ N) cstar (n N - k + 2) =
        (3 : ℝ) ^ (2 * γ N * k) * molecularRatio (M N).nu (γ N) cstar (n N + 2) := by
      unfold molecularRatio
      have e3 : (3 : ℝ) ^ (2 * γ N * ((n N + 2 : ℤ) : ℝ)) =
          (3 : ℝ) ^ (2 * γ N * ((n N - k + 2 : ℤ) : ℝ)) * (3 : ℝ) ^ (2 * γ N * k) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        push_cast
        ring
      have hp : (3 : ℝ) ^ (2 * γ N * k) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      rw [e3]
      field_simp
    have h0 : 0 ≤ molecularRatio (M N).nu (γ N) cstar (n N + 2) := by
      unfold molecularRatio
      positivity
    rw [e]
    exact mul_le_mul hN3 (hϱ N) h0 (by norm_num)
  have huk : u ≤ (diffusiveTime (M N) (n N - k)).toNNReal := by
    rw [hu]
    refine Real.toNNReal_le_toNNReal ?_
    have hσ := (((Hσ' (γ N) (M N) (hM N)).2 hN1b) (n N - k) (n N) (by omega)).1
    have hs : 0 < sigmaBar (M N) (n N) := (Annealed.sigmaBar (M N) _).2
    have hs' : 0 < sigmaBar (M N) (n N - k) := (Annealed.sigmaBar (M N) _).2
    have e : (3 : ℝ) ^ (2 * (n N - k)) = (3 : ℝ) ^ (2 * n N) * (2 * δ) := by
      have h9 : (2 * δ) = (3 : ℝ) ^ (-(2 * (k : ℤ))) := by
        rw [hδ, zpow_neg, zpow_mul, zpow_natCast, ← inv_pow]
        norm_num
        ring
      rw [h9, ← zpow_add₀ (by norm_num)]
      congr 1
      ring
    have hP : 0 < (3 : ℝ) ^ (2 * n N) := zpow_pos (by norm_num) _
    rw [hτ]
    unfold diffusiveTime
    rw [e, ← mul_div_assoc, div_le_div_iff₀ hs hs']
    have h5 := mul_le_mul_of_nonneg_left hσ (show 0 ≤ (3 : ℝ) ^ (2 * n N) * δ * 2 by positivity)
    unfold sigmaBar
    linear_combination h5
  -- the moments of `𝖬*` at the time `δτ_n`
  have hmom : lagExpect (M N) hd (hγ N) (m N) (fun ω w ↦
      pathMaxIncrement (cube 0 (m N)) (continuousSolution (M N) (m N) ξ ω) u w ^ (4 : ℝ)) ≤
        ENNReal.ofReal (2 * (C * (3 : ℝ) ^ (((n N - k : ℤ) : ℝ) * 4))) := by
    have hle := lllaw1_lagExpect_le (M N) (hM N) hc hd (hγ N) (by norm_num : (0 : ℝ) ≤ 4) (m N)
      (n N - k) ξ (c := 1) ENNReal.one_ne_top (t := u) huk
    simp only [one_mul] at hle
    have hsc := Hsc (γ N) (hγ N) hN1a (M N) (hM N) (hRot N) ξ hξ (n N - k) (m N) (by omega)
      hϱk hN4
    have hinv (S : ℝ≥0∞)
        (hS : ENNReal.ofReal ((3 : ℝ) ^ (-((n N - k : ℤ) : ℝ) * 4)) * S ≤ ENNReal.ofReal C) :
        S ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (((n N - k : ℤ) : ℝ) * 4)) := by
      have e : ENNReal.ofReal ((3 : ℝ) ^ (((n N - k : ℤ) : ℝ) * 4)) *
          ENNReal.ofReal ((3 : ℝ) ^ (-((n N - k : ℤ) : ℝ) * 4)) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num), neg_mul,
          add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      have := mul_le_mul_right hS (ENNReal.ofReal ((3 : ℝ) ^ (((n N - k : ℤ) : ℝ) * 4)))
      rwa [← mul_assoc, e, one_mul, ← ENNReal.ofReal_mul (by positivity), mul_comm _ C] at this
    refine (lllaw1_lagExpect_mono _ hd (hγ N) _ fun ω w ↦ le_self_add).trans (hle.trans ?_)
    rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (hinv _ hsc.1) (hinv _ hsc.2)
  -- the estimate for one sample
  obtain ⟨c, hc'⟩ : ∃ c : ℝ≥0∞,
      c = ENNReal.ofReal (4 * ((3 : ℝ) ^ (-(2 * n N))) ^ 2 / ε ^ 2) := ⟨_, rfl⟩
  have hct : c ≠ ⊤ := hc' ▸ ENNReal.ofReal_ne_top
  have hΩ : ∀ᵐ ω ∂(M N).P.toMeasure, ω ∈ OmegaReg d (γ N) := by
    have h := IntermittentField.ivbridge_regEvent_properties (M N) (hM N) hc
    rw [← (hM N).1]
    exact (mem_ae_iff_prob_eq_one h.1).2 h.2.1
  have hH (i : ℕ) (hi : i < K) :
      (((i : ℝ≥0) * u : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal ((T + 1) * τ) := by
    refine ENNReal.coe_le_coe.2 ?_
    rw [hu, ← Real.toNNReal_natCast, ← Real.toNNReal_mul (Nat.cast_nonneg i)]
    refine Real.toNNReal_le_toNNReal ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hτ0.le
    have h5 := Nat.floor_le (div_nonneg (show 0 ≤ T by linarith) hδ0.le)
    rw [le_div_iff₀ hδ0] at h5
    have h6 : (i : ℝ) ≤ (⌊T / δ⌋₊ : ℝ) + 1 := by exact_mod_cast (by omega : i ≤ ⌊T / δ⌋₊ + 1)
    have := mul_le_mul_of_nonneg_right h6 hδ0.le
    linarith
  set U : Set (Vec d) := cube 0 (m N - 2) with hU
  set L : (ℤ → ShellField d) → Vec d → PathLaw d := fun ω ↦
    cutoffDiffusion hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) ω with hL
  set S : Set (ContinuousPath (Vec d)) :=
    {w | ContinuousPath.exitTime U w ≤ ENNReal.ofReal ((T + 1) * τ)} with hS
  have hSm : MeasurableSet S := measurableSet_le
    (ContinuousPath.measurable_exitTime U (cube_isDomain (0 : Vec d) (m N - 2)).1) measurable_const
  have hω : ∀ᵐ ω ∂(M N).P.toMeasure,
      startAverage (L ω) U (fun w ↦
          if ∃ s ∈ Icc (0 : ℝ) t₀, ∃ s' ∈ Icc (0 : ℝ) t₀, |s - s'| ≤ δ ∧
            ε < |Af N ξ ω w s - Af N ξ ω w s'| then 1 else 0) ≤
        startAverage (L ω) U (S.indicator 1) +
          c * K * 64 * startAverage (L ω) U (fun w ↦
            pathMaxIncrement (cube 0 (m N)) (continuousSolution (M N) (m N) ξ ω) u w
              ^ (4 : ℝ)) := by
    filter_upwards [hΩ] with ω hω
    set E : Set (ContinuousPath (Vec d)) := {w | ∃ s ∈ Icc (0 : ℝ) t₀, ∃ s' ∈ Icc (0 : ℝ) t₀,
      |s - s'| ≤ δ ∧ ε < |Af N ξ ω w s - Af N ξ ω w s'|} with hE
    have e : (fun w ↦ if ∃ s ∈ Icc (0 : ℝ) t₀, ∃ s' ∈ Icc (0 : ℝ) t₀, |s - s'| ≤ δ ∧
        ε < |Af N ξ ω w s - Af N ξ ω w s'| then 1 else 0) =
        E.indicator (1 : ContinuousPath (Vec d) → ℝ≥0∞) := by
      funext w
      simp only [hE, indicator_apply, mem_ofPred_eq, Pi.one_apply]
    rw [e]
    refine lllaw2_startAverage_le hd (hγ N) (M N) (m N) hω ξ hξ u K _ c hct hH E ?_
    intro g w hfin halive hwE
    obtain ⟨s, hs, s', hs', hss, hosc⟩ := hwE
    set A : ℝ≥0 → ℝ≥0∞ := fun t ↦ pathDissipation (cube 0 (m N)) (M N).nu g t w with hA
    obtain ⟨f, hf⟩ : ∃ f : ℝ≥0 → ℝ, f = fun t ↦ (3 : ℝ) ^ (-(2 * n N)) * (A t).toReal := ⟨_, rfl⟩
    have ha : 0 < (3 : ℝ) ^ (-(2 * n N)) := zpow_pos (by norm_num) _
    have hfm : Monotone f := fun a b hab ↦ by
      rw [hf]
      exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hfin b).ne
        (lllaw1_pathDissipation_mono _ _ _ hab w)) ha.le
    have hTt : Icc (0 : ℝ) t₀ ⊆ Icc 0 T := Icc_subset_Icc_right (hT ▸ le_max_left _ _)
    have hosc' : ε < |f (s * τ).toNNReal - f (s' * τ).toNNReal| := by
      rw [hf, hτ]
      exact hosc
    obtain ⟨i, hi, hinc⟩ := lllaw2_exists_adjacent hfm hδ0 hτ0.le (hTt hs) (hTt hs') hss hosc'
    rw [← hK] at hi
    rw [← hu] at hinc
    have hgm : Measurable g := measurable_const.add (Lp.stronglyMeasurable _).measurable
    have hexit_i : (((i : ℝ≥0) * u : ℝ≥0) : ℝ≥0∞) < ContinuousPath.exitTime (cube 0 (m N)) w :=
      (halive i hi).trans_le
        (ContinuousPath.exitTime_mono (cube_sub_two_subset 0 (m N)) w)
    have hadd := (Process.ljmartB_pathDissipation_add (M N).nu hgm ((i : ℝ≥0) * u) u w hexit_i).2
    have hnext : A (((i : ℝ≥0) + 1) * u) = A ((i : ℝ≥0) * u) +
        pathDissipation (cube 0 (m N)) (M N).nu g u (ContinuousPath.shift ((i : ℝ≥0) * u) w) := by
      rw [add_mul, one_mul]
      exact hadd
    have hX : pathDissipation (cube 0 (m N)) (M N).nu g u
        (ContinuousPath.shift ((i : ℝ≥0) * u) w) ≠ ⊤ :=
      ((le_add_self.trans_eq hnext.symm).trans_lt (hfin _)).ne
    have hdiff : f (((i : ℝ≥0) + 1) * u) - f ((i : ℝ≥0) * u) = (3 : ℝ) ^ (-(2 * n N)) *
        (pathDissipation (cube 0 (m N)) (M N).nu g u
          (ContinuousPath.shift ((i : ℝ≥0) * u) w)).toReal := by
      simp only [hf]
      rw [hnext, ENNReal.toReal_add (show A ((i : ℝ≥0) * u) ≠ ⊤ from (hfin _).ne) hX]
      ring
    rw [hdiff] at hinc
    have h1 := lllaw2_one_le_mul_sq hε hX hinc
    rw [← hc'] at h1
    exact h1.trans (Finset.single_le_sum
      (f := fun i : ℕ ↦ c * pathDissipation (cube 0 (m N)) (M N).nu g u
        (ContinuousPath.shift ((i : ℝ≥0) * u) w) ^ 2)
      (fun _ _ ↦ zero_le) (Finset.mem_range.2 hi))
  -- integration over the shells
  have hSmeas : Measurable fun ω ↦ startAverage (L ω) U (S.indicator 1) :=
    Paths.measurable_startAverage (G := fun _ ↦ S.indicator 1)
      (Paths.measurable_lintegral_cutoffDiffusion (M N) (hM N) hc hd (hγ N)
        ⟨(M N).nu, (M N).nu_pos⟩ (m N) (f := id) measurable_id
        (Φ := fun q ↦ S.indicator (1 : ContinuousPath (Vec d) → ℝ≥0∞) q.2)
        ((measurable_one.indicator hSm).comp measurable_snd))
  have hcK : c * K * 64 ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hct (ENNReal.natCast_ne_top K)) (by norm_num)
  have hmain : lagExpect (M N) hd (hγ N) (m N) (fun ω w ↦
      if ∃ s ∈ Icc (0 : ℝ) t₀, ∃ s' ∈ Icc (0 : ℝ) t₀, |s - s'| ≤ δ ∧
        ε < |Af N ξ ω w s - Af N ξ ω w s'| then 1 else 0) ≤
      lagExpect (M N) hd (hγ N) (m N) (fun _ w ↦ S.indicator 1 w) +
        c * K * 64 * lagExpect (M N) hd (hγ N) (m N) (fun ω w ↦
          pathMaxIncrement (cube 0 (m N)) (continuousSolution (M N) (m N) ξ ω) u w ^ (4 : ℝ)) := by
    refine (lintegral_mono_ae hω).trans_eq ?_
    rw [lintegral_add_left hSmeas, lintegral_const_mul' _ _ hcK]
    rfl
  have hfirst : lagExpect (M N) hd (hγ N) (m N) (fun _ w ↦ S.indicator 1 w) ≤
      ENNReal.ofReal (η / 2) := by
    refine le_trans (lllaw1_lagExpect_mono _ hd (hγ N) _ fun ω w ↦ le_of_eq ?_) hN5
    simp only [hS, hU, hτ, indicator_apply, mem_ofPred_eq, Pi.one_apply]
  have hsecond : c * K * 64 * lagExpect (M N) hd (hγ N) (m N) (fun ω w ↦
      pathMaxIncrement (cube 0 (m N)) (continuousSolution (M N) (m N) ξ ω) u w ^ (4 : ℝ)) ≤
      ENNReal.ofReal (η / 2) := by
    refine (mul_le_mul_right hmom _).trans ?_
    rw [hc', ← ENNReal.ofReal_natCast K, show (64 : ℝ≥0∞) = ENNReal.ofReal 64 by norm_num,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      ((lllaw2_arith hC0 hδ0 hKT k hδ (n N)).trans hsmall)
  refine hmain.trans ((add_le_add hfirst hsecond).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end

end LagrangianIntermittency.PathLaw
