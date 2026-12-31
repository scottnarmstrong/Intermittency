module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
import AnomalousScaling.TwoLevel.Window.Objects
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import QuenchedIntermittency.Lower.Ninth.Real
import IntermittentField.Inviscid.Cells.Structure

/-! # Corollary 3.2 (the central ninth) from Theorem 3.1 (`05-lower.tex:47-49`)

`qininth_lower_bound_ninth_of_interior`: the statement of `lower_bound_ninth` with the conclusion of
`lower_bound_interior` as its only extra premise `hT`. The proof applies `hT` with `U = □_{m-2}`
(`m' = m - 2`, `y = 0`) and `k = k_N = ⌈(3/c₀) log (N+3)⌉`, with `C_n = (4 log 3 / c₀)(1 + C_exp)`
and `c_n = 3^{-(1+C_exp)} c_s`; the almost sure clause is Borel–Cantelli. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped Pointwise

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

private lemma one_le_blockLength {κ γ : ℝ} (hκ : 2 / 3 < κ) (hγ : 0 < γ) (hγ3 : γ ≤ 1 / 3) :
    (1 : ℝ) ≤ (blockLength κ γ : ℝ) := by
  have h1 : Real.logb 3 γ ≤ -1 := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 3) hγ hγ3
    rwa [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at this
  have h2 : 1 ≤ |Real.logb 3 γ| := by rw [abs_of_neg (by linarith)]; linarith
  have h3 : (0 : ℝ) < κ * |Real.logb 3 γ| := by nlinarith
  have : (1 : ℤ) ≤ blockLength κ γ := by
    unfold blockLength; rw [Int.one_le_ceil_iff]; exact h3
  exact_mod_cast this

/-- `γ p² ≤ 1` for `p ≤ c_♭ (γ h)^{-1/2}`, `c_♭ ≤ 1`, `h ≥ 1`. -/
private lemma gamma_mul_sq_le {cflat γ h p : ℝ} (hc1 : cflat ≤ 1) (hγ : 0 < γ) (hh : 1 ≤ h)
    (hp : 0 ≤ p) (hpf : p ≤ cflat * (γ * h) ^ (-(1 / 2 : ℝ))) : γ * p ^ 2 ≤ 1 := by
  have hgh : 0 < γ * h := by positivity
  have hs : (γ * h) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (γ * h))⁻¹ := by
    rw [Real.rpow_neg hgh.le, Real.sqrt_eq_rpow, one_div]
  have hsq := Real.sqrt_pos.2 hgh
  have h1 : p * Real.sqrt (γ * h) ≤ 1 := by
    rw [hs] at hpf
    have := mul_le_mul_of_nonneg_right hpf hsq.le
    rw [mul_assoc, inv_mul_cancel₀ hsq.ne', mul_one] at this
    by_cases hc : 0 ≤ cflat
    · linarith
    · have : cflat < 0 := not_le.1 hc
      nlinarith [inv_pos.2 hsq]
  have h2 : (p * Real.sqrt (γ * h)) ^ 2 ≤ 1 := by
    have : 0 ≤ p * Real.sqrt (γ * h) := by positivity
    nlinarith
  rw [mul_pow, Real.sq_sqrt hgh.le] at h2
  nlinarith [sq_nonneg p, mul_pos hγ (by linarith : (0 : ℝ) < h)]

private lemma spatialAvg_eq [NeZero d] (M : ABKModel d) (p : ℝ) (m n : ℤ) (hl : n + 2 ≤ m) (ξ : Vec d)
    (ω : ℤ → ShellField d) :
    spatialAvg M p m n hl ξ ω =
      cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt (m - 2) 0) (m - 2)}
        fun z ↦ Book.Ch02.vecNorm
          (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p := by
  have hst : cellIndex d n (m - 2) =
      {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt (m - 2) 0) (m - 2)} := by
    ext z; rw [TwoLevel.latticePt_zero]; simp only [cube]; rw [zero_vadd]; rfl
  unfold spatialAvg
  exact ivcells_cellAvg_congr hst fun z ↦ rfl

theorem qininth_lower_bound_ninth_of_interior (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (hT :
    haveI : NeZero d := ⟨by omega⟩
      ∃ (cflat c₀ Cexp Cα C₆ C₁ : ℝ) (k₀ Δ : ℕ), 0 < cflat ∧ cflat ≤ 1 ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
        1 ≤ Cexp ∧ 1 ≤ Cα ∧ 1 ≤ C₆ ∧ 1 ≤ C₁ ∧ 1 ≤ k₀ ∧ 1 ≤ Δ ∧
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ cs γstar : ℝ, 0 < cs ∧ cs ≤ 1 ∧ 0 < γstar ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γstar →
        let h : ℝ := blockLength κ γ
        let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
        let kin : ℤ := max 2 ⌈C₆ * p / h⌉ * blockLength κ γ + 2
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ (m : ℤ) (hl : n + 2 ≤ m) (m' : ℤ) (y : Fin d → ℤ),
          cube (latticePt m' y) m' ⊆ cube 0 (m - 2) → (k₀ : ℤ) + kin ≤ m' - n →
        ∀ k : ℤ, (k₀ : ℤ) ≤ k → k ≤ m' - n - kin →
        ∃ G : Set (ℤ → ShellField d),
          M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * k))) ∧
          ∀ η : ℝ, 0 < η →
            C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
                ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
                  (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
          ∀ ω ∈ G, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            η ≤ vecDot ξ (matVecMul (energyTensor M m (cube (latticePt m' y) m') ω) ξ) →
            ENNReal.ofReal (cs ^ p * η ^ (p / 2) *
                (3 : ℝ) ^ (-(γ * (growthExponent d p * (1 + Cexp / h) - p / 2) *
                  ((m - m' + k : ℤ) : ℝ)))) * structureFn M e' p m n hl ≤
              ENNReal.ofReal (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt m' y) m'}
                fun z ↦ Book.Ch02.vecNorm
                  (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p)) :
    ∃ cflat C₁ Cn : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ 1 ≤ C₁ ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γstar cn : ℝ, 0 < γstar ∧ 0 < cn ∧ cn ≤ 1 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γstar →
      let h : ℝ := blockLength κ γ
      let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      (∃ N₀ : ℕ,
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ N : ℕ, N₀ ≤ N → ∀ hl : n + 2 ≤ n + N,
        ∃ G : Set (ℤ → ShellField d),
          M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
          ∀ ω ∈ G, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            η ≤ vecDot ξ (matVecMul (energyTensor M (n + N) (cube 0 (n + N - 2)) ω) ξ) →
            ENNReal.ofReal (cn ^ p * η ^ (p / 2) *
                ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d p))) *
              structureFn M e' p (n + N) n hl ≤
              ENNReal.ofReal (spatialAvg M p (n + N) n hl ξ ω)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop, ∀ hl : n + 2 ≤ n + N,
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          η ≤ vecDot ξ (matVecMul (energyTensor M (n + N) (cube 0 (n + N - 2)) ω) ξ) →
          ENNReal.ofReal (cn ^ p * η ^ (p / 2) *
              ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d p))) *
            structureFn M e' p (n + N) n hl ≤
            ENNReal.ofReal (spatialAvg M p (n + N) n hl ξ ω) := by
  obtain ⟨cflat, c₀, Cexp, Cα, C₆, C₁, k₀, Δ, hcf0, hcf1, hc0, hc01, hCe, hCα, h6, hC1, hk₀, hΔ,
    H⟩ := hT
  have : NeZero d := ⟨by omega⟩
  refine ⟨cflat, C₁, 4 * Real.log 3 / c₀ * (1 + Cexp), hcf0, hcf1, hC1, fun Cmol hCmol ↦ ?_⟩
  obtain ⟨cs, γs, hcs0, hcs1, hγs, H2⟩ := H Cmol hCmol
  have hcn0 : 0 < (3 : ℝ) ^ (-(1 + Cexp)) * cs := by positivity
  have hcn1 : (3 : ℝ) ^ (-(1 + Cexp)) * cs ≤ 1 := by
    have : (3 : ℝ) ^ (-(1 + Cexp)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    nlinarith
  refine ⟨min γs (1 / 3), _, lt_min hγs (by norm_num), hcn0, hcn1, fun γ hγ hγle ↦ ?_⟩
  have hγs' : γ ≤ γs := hγle.trans (min_le_left _ _)
  have hγ3 : γ ≤ 1 / 3 := hγle.trans (min_le_right _ _)
  have H3 := H2 γ hγ hγs'
  have hh := one_le_blockLength hκ.1 hγ hγ3
  dsimp only at H3 ⊢
  generalize hhg : (blockLength κ γ : ℝ) = h at hh H3 ⊢
  intro η hη hη1
  set pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ)) with hpflat
  obtain ⟨K, hK⟩ := Ninth.exists_eta_small (C₁ := C₁) (Cα := Cα) (γ := γ) (Δ := Δ) (η := η)
    (by linarith) hΔ hη
  set kinf : ℤ := max 2 ⌈C₆ * pflat / h⌉ * blockLength κ γ + 2 with hkinf
  have hev : ∀ᶠ N : ℕ in atTop, (k₀ : ℝ) ≤ Ninth.depth c₀ N ∧ (K : ℝ) ≤ Ninth.depth c₀ N ∧
      (Ninth.depth c₀ N : ℝ) + 2 + kinf ≤ N ∧ 2 ≤ N := by
    filter_upwards [(Ninth.tendsto_depth hc0).eventually_ge_atTop (k₀ : ℝ),
      (Ninth.tendsto_depth hc0).eventually_ge_atTop (K : ℝ),
      Ninth.eventually_depth_le hc0 (kinf : ℝ), eventually_ge_atTop 2] with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  have hGex : ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ N : ℕ, N₀ ≤ N → ∀ hl : n + 2 ≤ n + N,
        ∃ G : Set (ℤ → ShellField d),
          M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
          ∀ ω ∈ G, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            η ≤ vecDot ξ (matVecMul (energyTensor M (n + N) (cube 0 (n + N - 2)) ω) ξ) →
            ENNReal.ofReal ((3 ^ (-(1 + Cexp)) * cs) ^ p * η ^ (p / 2) *
                ((N : ℝ) + 3) ^ (-(4 * Real.log 3 / c₀ * (1 + Cexp) * γ * growthExponent d p))) *
              structureFn M e' p (n + N) n hl ≤
              ENNReal.ofReal (spatialAvg M p (n + N) n hl ξ ω) := by
    intro M hM hrot e' he p hp2 hpf n hn N hN hl
    obtain ⟨hk0, hKN, hNk, hN2⟩ := hN₀ N hN
    have hkin : max 2 ⌈C₆ * p / h⌉ * blockLength κ γ + 2 ≤ kinf := by
      have h1 : ⌈C₆ * p / h⌉ ≤ ⌈C₆ * pflat / h⌉ := Int.ceil_mono (by
        have : (0 : ℝ) < h := by linarith
        gcongr)
      have h2 : (1 : ℤ) ≤ blockLength κ γ := by rw [← hhg] at hh; exact_mod_cast hh
      have := max_le_max (le_refl (2 : ℤ)) h1
      rw [hkinf]
      have := mul_le_mul_of_nonneg_right this (by omega : (0 : ℤ) ≤ blockLength κ γ)
      omega
    have hNk' : Ninth.depth c₀ N + 2 + kinf ≤ N := by exact_mod_cast hNk
    have hk0' : (k₀ : ℤ) ≤ Ninth.depth c₀ N := by exact_mod_cast hk0
    obtain ⟨G, hG, hGb⟩ := H3 M hM hrot e' he p hp2 hpf n hn (n + N) hl (n + N - 2) 0
      (by rw [TwoLevel.latticePt_zero]) (by omega) (Ninth.depth c₀ N) hk0' (by omega)
    refine ⟨G, hG.trans (ENNReal.ofReal_le_ofReal ?_), fun ω hω ξ hξ hηξ ↦ ?_⟩
    · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [Real.rpow_def_of_pos (by positivity)]
      refine Real.exp_le_exp.2 ?_
      have := Ninth.depth_ge (c₀ := c₀) N
      have h3 : 3 * Real.log ((N : ℝ) + 3) ≤ c₀ * (Ninth.depth c₀ N : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hc0] at this
        linarith
      linarith
    · have e2 : (((n + N : ℤ) - (n + N - 2) : ℤ) : ℝ) = 2 := by push_cast; ring
      have e3 : (((n + N : ℤ) - (n + N - 2) + Ninth.depth c₀ N : ℤ) : ℝ) =
          2 + Ninth.depth c₀ N := by push_cast; ring
      have hb := hGb η hη (by rw [e2]; exact hK _ (by exact_mod_cast hKN)) ω hω ξ hξ
        (by rw [TwoLevel.latticePt_zero]; exact hηξ)
      rw [e3] at hb
      obtain ⟨hA0, h2A⟩ := Ninth.growth_facts (d := d) (by omega) hp2 hγ
        (gamma_mul_sq_le hcf1 hγ hh (by linarith) hpf)
      refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
        (hb.trans_eq (by rw [spatialAvg_eq]))
      exact Ninth.ninth_exponent_le hc0 hA0 hγ (by linarith) hh (by linarith) hcs0.le hη.le h2A
        (by have : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg _
            linarith) (by linarith [Ninth.depth_le hc0 hc01 N])
  refine ⟨⟨N₀, hGex⟩, fun M hM hrot e' he p hp2 hpf n hn ↦ ?_⟩
  classical
  have hl2 : ∀ N : ℕ, N₀ ≤ N → n + 2 ≤ n + N := fun N hN ↦ by
    have := (hN₀ N hN).2.2.2; omega
  let G : ℕ → Set (ℤ → ShellField d) := fun N ↦
    if hN : N₀ ≤ N then Classical.choose (hGex M hM hrot e' he p hp2 hpf n hn N hN (hl2 N hN))
    else Set.univ
  have hGm : ∀ N : ℕ, M.P.toMeasure (G N)ᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) := by
    intro N
    by_cases hN : N₀ ≤ N
    · simp only [G, hN, ↓reduceDIte]
      exact (Classical.choose_spec (hGex M hM hrot e' he p hp2 hpf n hn N hN (hl2 N hN))).1
    · simp [G, hN]
  have hsm : Summable fun N : ℕ ↦ C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ)) := by
    refine Summable.mul_left C₁ ?_
    have := (summable_nat_add_iff 3).2 (Real.summable_nat_rpow.2 (by norm_num : (-3 : ℝ) < -1))
    simpa using this
  have hsum : (∑' N, M.P.toMeasure (G N)ᶜ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' N : ℕ,
      ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ)))) ?_ (ENNReal.tsum_le_tsum hGm)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun N ↦ by positivity) hsm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop N₀] with N hωN hN hl ξ hξ hηξ
  have hωG : ω ∈ G N := by simpa using hωN
  simp only [G, hN, ↓reduceDIte] at hωG
  exact (Classical.choose_spec (hGex M hM hrot e' he p hp2 hpf n hn N hN (hl2 N hN))).2 ω hωG ξ hξ
    hηξ

end

end QuenchedIntermittency
