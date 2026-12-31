module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.meanFactor
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Ext.Induct.Main
import AnomalousScaling.Frozen.inner_smallest_scale
import ScalarMultifractal.OrderOne.Clock.Bridge

/-!
# One block of the renormalization from the order one: almost monotonicity and the normalized ratio

The intermediate conclusions of the proof of Theorem 3.5 of *The multifractal structure* at `ν > 0`
(`sections/06-pressure.tex:43-52`), for `𝒮_p(m; n)` with `1 ≤ p ≤ c (γ h)^{-1/2}`: the condition `𝓗_{3/2}` of AZ at
every scale, and (e.pr.normstep), the ratio of the values normalized by the mean factors over one block `h`. They
extend `structureFn_almost_monotone` and `exconv_step` of *The intermittent field* (`p ≥ 2`) to the order one, and to
every `R` with `h ≥ H_*(1 + R)`.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.OrderOne.Clock

/-- **The steps of one block, `p ≥ 1`, `ν > 0`**, with `h = blockLength κ γ`: `𝒮_p(s; n) ≤ 3/2 𝒮_p(s'; n)` if `h ∣ s' - s`
or `s = n + 2`; and from the scale `n + 2 + J₀ h` on, `y(s) = 𝒮_p(s; n) / b_s^p` satisfies `y(s) ≤ y(s + h)` and
`|y(s + h) / y(s) - exp (A_d(p) log (S_{s+h} / S_s))| ≤ C p² γ`. -/
theorem exists_structureFn_block_step (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₀ : ℕ, ∃ c C Hstar γ₀ : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ Hstar ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        2 * Hstar ≤ blockLength κ γ ∧ 2 ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ R : ℝ, 0 ≤ R → Hstar * (1 + R) ≤ blockLength κ γ →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
        (∀ (s s' : ℤ) (hs : n + 2 ≤ s) (hss' : s ≤ s'), blockLength κ γ ∣ s' - s ∨ s = n + 2 →
          structureFn M e' p s n hs ≤ ENNReal.ofReal (3 / 2) * structureFn M e' p s' n (hs.trans hss')) ∧
        ∀ (s : ℤ) (hs : n + 2 ≤ s) (hs' : n + 2 ≤ s + blockLength κ γ), n + 2 + J₀ * blockLength κ γ ≤ s →
          let y := (structureFn M e' p s n hs).toReal / meanFactor M s ^ p
          let y' := (structureFn M e' p (s + blockLength κ γ) n hs').toReal /
            meanFactor M (s + blockLength κ γ) ^ p
          3 / 4 ≤ meanFactor M s ∧ 3 / 4 ≤ meanFactor M (s + blockLength κ γ) ∧ 0 < y ∧ y ≤ y' ∧
          |y' / y - Real.exp (growthExponent d p *
            height M.nu γ cstar (s + blockLength κ γ) (s - 2))| ≤ C * p ^ 2 * γ := by
  obtain ⟨J₀, c, C, Hstar, γ₀, hc, hC, hHstar, hγ₀, hγ₀', H⟩ :=
    Pressure.pressure_growth d hd cstar hcstar κ hκ
  obtain ⟨_, -, -, H⟩ := H 0 le_rfl
  obtain ⟨-, γ₁, _, hγ₁, -, -, HB⟩ := inner_smallest_scale d hd cstar hcstar
  refine ⟨J₀, c, C, Hstar, min γ₀ γ₁, hc, hC, hHstar, lt_min hγ₀ hγ₁, (min_le_left _ _).trans hγ₀',
    fun γ hγ hγle ↦ ?_⟩
  obtain ⟨hh, h2, -, H⟩ := H γ hγ (hγle.trans (min_le_left _ _))
  -- the block length is a positive natural number `h`
  have hh₀ : 0 < (blockLength κ γ).toNat := by
    have : (0 : ℝ) < (blockLength κ γ).toNat := by linarith only [hh, hHstar]
    exact_mod_cast this
  have hhZ : ((blockLength κ γ).toNat : ℤ) = blockLength κ γ :=
    Int.toNat_of_nonneg (Int.lt_toNat.1 hh₀).le
  generalize (blockLength κ γ).toNat = h at hh₀ hh h2 H hhZ
  rw [← hhZ]
  simp only [Int.cast_natCast]
  refine ⟨hh, h2, fun M hM hrot p hp hpc e' he R hR hRh n hρ ↦ ?_⟩
  have hbr {m : ℤ} (hm : n + 2 ≤ m) := structureFn_eq_structureFunction_of_pos M hrot hm he he
    (zero_lt_one.trans_le hp)
  obtain ⟨-, hmono, hstep, hy, -⟩ := H p hp hpc R hR hRh M hM hrot n hρ e' e' he he
  -- a scale is `n + 2 + (r + a h)` with `r < h`
  have hscale {s : ℤ} (hs : n + 2 ≤ s) : ∃ (r : Fin h) (a : ℕ), s = n + 2 + ((r + a * h : ℕ) : ℤ) := by
    refine ⟨⟨(s - n - 2).toNat % h, Nat.mod_lt _ hh₀⟩, (s - n - 2).toNat / h, ?_⟩
    simp only [Nat.mod_add_div']
    omega
  refine ⟨fun s s' hs hss' hor ↦ ?_, fun s hs hs' hsJ ↦ ?_⟩
  · rw [hbr, hbr]
    obtain ⟨r, a, rfl⟩ := hscale hs
    rcases hor with ⟨k, hk⟩ | hor
    · have hk₀ : 0 ≤ k := by
        by_contra hk'
        have := mul_neg_of_pos_of_neg (Int.natCast_pos.2 hh₀) (not_le.1 hk')
        omega
      lift k to ℕ using hk₀
      rw [show s' = n + 2 + ((r + (a + k) * h : ℕ) : ℤ) by push_cast at hk ⊢; linarith only [hk]]
      exact (hmono r a (a + k) (Nat.le_add_right _ _)).2.2.1
    · obtain ⟨r', a', rfl⟩ := hscale (hs.trans hss')
      rw [hor]
      simpa only [Nat.cast_zero, add_zero] using (hmono r' a' a' le_rfl).2.2.2
  · rw [hbr, hbr]
    obtain ⟨r, a, rfl⟩ := hscale hs
    have ha : J₀ ≤ a := by
      have h₁ : J₀ * h < (a + 1) * h := by
        have : J₀ * h ≤ r + a * h := by exact_mod_cast (by linarith only [hsJ] :
          (J₀ : ℤ) * h ≤ ((r + a * h : ℕ) : ℤ))
        have := r.2
        rw [add_mul, one_mul]
        omega
      exact Nat.lt_succ_iff.1 (lt_of_mul_lt_mul_right h₁ (Nat.zero_le _))
    have hb (l : ℤ) (hl : n + 2 ≤ l) : 3 / 4 ≤ meanFactor M l := by
      obtain ⟨h₀, h₂, -⟩ := ((HB γ hγ (hγle.trans (min_le_right _ _)) M hM hrot).2 n e' e' he he).1 l hl 2 le_rfl
      rw [Real.rpow_two, Real.rpow_two] at h₂
      exact le_of_sq_le_sq h₂ h₀.le
    refine ⟨hb _ hs, hb _ hs', ?_⟩
    have hs₁ : n + 2 + ((r + a * h : ℕ) : ℤ) + h = n + 2 + ((r + (a + 1) * h : ℕ) : ℤ) := by
      push_cast; ring
    have hτ : height M.nu γ cstar (n + 2 + ((r + a * h : ℕ) : ℤ) + h) (n + 2 + ((r + a * h : ℕ) : ℤ) - 2) =
        tau M.nu γ cstar (n + 2 + ((r + a * h : ℕ) : ℤ)) h := by
      rw [height, sub_add_cancel, show (n + 2 + ((r + a * h : ℕ) : ℤ) + h -
        (n + 2 + ((r + a * h : ℕ) : ℤ) - 2) - 2).toNat = h by omega]
    rw [hτ, hs₁]
    obtain ⟨hpos, hr⟩ := hstep r (a + 1) (by omega)
    exact ⟨hpos, hy r (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) (Nat.le_succ a), hr⟩

end ScalarMultifractal.OrderOne.Clock
