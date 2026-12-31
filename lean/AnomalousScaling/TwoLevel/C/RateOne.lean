module

public import AnomalousScaling.Interfaces.TwoLevel
import AnomalousScaling.TwoLevel.C.Majorant
import AnomalousScaling.TwoLevel.C.Pointwise
import AnomalousScaling.TwoLevel.C.Remainders
import AnomalousScaling.TwoLevel.Descent.Main
import AnomalousScaling.TwoLevel.WindowAB.ErrorExpansion
import AnomalousScaling.Common.Range.Arithmetic

/-!
# Theorem 9.2(c) from rate-one bounds of part (a)

AZ `09-two-levels.tex:76-79,577-593`. The proof of part (c) uses, of the variables `Y₁`, `𝔇`, `𝔇'`
of part (a), the bounds of (a) and the fact that their expansions have **rate at most one**
(`09:220`, `09:590`): admissibility with rate bound `16`, since the sixteenth power must be
admissible. The theorem below takes these facts for one configuration at a time and proves every
clause of `AnomalousScaling.Interfaces.TwoLevelCStmt`. The printed statement of (a) says only "admissible", which
allows rate two; `AnomalousScaling.Interfaces.TwoLevelAStmt` records rate one.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- The sixteenth power bounds the rate and degree of each index of an admissible variable. -/
private theorem two_c_unpack {d : ℕ} [NeZero d] {M : ABKModel d} {CX δcnt ε₀ : ℝ} {h : ℕ}
    {T : Finset ℤ} {V : Window d} {cV : ℤ} {s₀ rs Ct p : ℝ} {D a : ℕ}
    {Y : (ℤ → ShellField d) → ℝ≥0∞} {B : ℝ≥0∞ → ℝ≥0∞}
    (H : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B) :
    AEMeasurable Y M.P.toMeasure ∧ ∃ (ι : Type) (_ : Countable ι)
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
      (∀ α, (E.index α).Admissible (D / 16) (a / 16)) ∧
        ∀ q, E.norm CX (radiusProfile Ct p M.gamma rs) q ≤ B q := by
  obtain ⟨hY, ι, hι, E, hE, hP, hB⟩ := H
  refine ⟨hY, ι, hι, E, fun α ↦ ?_, hB⟩
  obtain ⟨j, hr, hl⟩ := two_c_index_of_power E 15 α
  have h1 := (hP j).1
  have h2 := (hP j).2.1
  rw [hl] at h1
  rw [hr] at h2
  exact ⟨by omega, by omega, (hE α).2.2⟩

/-- The scale gap `L - L' ≥ h` makes the forcing of the child negligible on the grandchild. -/
private theorem two_c_decay {κ γ : ℝ} (hκ : 2 / 3 < κ) (hγ : 0 < γ) (hγ256 : γ ≤ 1 / 256)
    {h : ℕ} (hh : (h : ℤ) = blockLength κ γ) {k : ℤ} (hk : (h : ℤ) ≤ k) :
    (3 : ℝ) ^ (-((7 / 8 - γ) * (k : ℝ))) ≤ Real.sqrt γ := by
  have hγ1 : γ ≤ 1 := hγ256.trans (by norm_num)
  have he : (0 : ℝ) ≤ 7 / 8 - γ := by linarith only [hγ256]
  have h3 := AnomalousScaling.Range.three_rpow_neg_block_length_le hγ hγ1 hh
  have hk' : (h : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (3 : ℝ) ^ (-((7 / 8 - γ) * (k : ℝ))) ≤ ((3 : ℝ) ^ (-(h : ℝ))) ^ (7 / 8 - γ) := by
    rw [← Real.rpow_mul zero_le_three]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := mul_le_mul_of_nonneg_left hk' he
    linarith only [this]
  refine h1.trans ((Real.rpow_le_rpow (Real.rpow_nonneg zero_le_three _) h3 he).trans ?_)
  rw [← Real.rpow_mul hγ.le, Real.sqrt_eq_rpow]
  refine Real.rpow_le_rpow_of_exponent_ge hγ hγ1 ?_
  have h4 := mul_le_mul hκ.le (show (7 / 8 - 1 / 256 : ℝ) ≤ 7 / 8 - γ by linarith only [hγ256])
    (by norm_num) (by linarith only [hκ])
  linarith only [h4]

/-- **Theorem 9.2(c)**, from the facts of part (a) with rate at most one (`09:577-593`). The
constant `C_A` is that of part (a); the bounds of `Y₁`, `𝔇`, `𝔇'` are used at the one order
`8 q_* p`. -/
theorem exists_two_level_c_of_rate_one (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Cδ : ℝ) (hCδ : 1 ≤ Cδ) (cT : ℝ) (hcT : cT ∈ Set.Ioc (0 : ℝ) 1)
    (ε₀ δcnt CX : ℝ) (hε₀ : ε₀ ∈ Set.Ioc 0 (1 / 4)) (hδcnt : δcnt ∈ Set.Ioc 0 1) (hCX : 1 ≤ CX)
    (J0 Nstar aStar : ℕ) (s₀ : ℝ) (haStar : 32 ≤ aStar) (hs₀ : 0 < s₀) (hs₀' : s₀ ≤ 1 / 32) :
    ∃ E₀ : ℝ, ∀ (Estar : ℝ) (N D : ℕ), E₀ ≤ Estar →
      Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3 →
      max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4 →
      2 ^ 12 * N ≤ D →
    ∃ Ct₀ : ℝ, 1 ≤ Ct₀ ∧ ∀ Ct : ℝ, Ct₀ ≤ Ct → ∀ CA : ℝ, 0 ≤ CA →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let h := (blockLength κ M.gamma).toNat
      let rs := rStar cT cstar M.gamma h
      let qs : ℝ := 16 * ((D : ℝ) + 3)
    ∀ (n : ℤ) (h3 : ℕ) (L' L m : ℤ) (hs : IsTwoScales n h J0 Nstar h3 L' L m)
      (i : pairIndex d n L' L m),
      let Wz := cube (latticePt n i.1.1) L
      let W' := cube (latticePt n i.1.2) L'
      let decay := fun (top l : ℤ) ↦
        ENNReal.ofReal ((3 : ℝ) ^ (-((7 / 8 - γ) * ((top - l : ℤ) : ℝ))))
      let B := fun q : ℝ≥0∞ ↦
        if q = ENNReal.ofReal (8 * qs * p) then ENNReal.ofReal (CA * Real.sqrt (p * γ)) else ⊤
      -- the facts of part (a)
      (∃ Y₁ 𝔇 𝔇' : (ℤ → ShellField d) → ℝ≥0∞,
        (∀ (Wr : Window d) (T : Finset ℤ), (Wr.rot : Mat d) = 1 → Wr.centre = latticePt n i.1.2 →
          Wr.scale = L' → IsRoot h Nstar Wr L T →
          IsAdmissibleAtRoot M CX δcnt ε₀ h T Wr L s₀ rs Ct p (D / 4) 16 Y₁ B ∧
          IsAdmissibleAtRoot M CX δcnt ε₀ h T Wr L s₀ rs Ct p (D / 4) 16 𝔇 B ∧
          IsAdmissibleAtRoot M CX δcnt ε₀ h T Wr L s₀ rs Ct p (D / 4) 16 𝔇' B) ∧
        ∀ᵐ ω ∂M.P.toMeasure,
          (∀ ξ : Vec d,
            normalizedSize (sigmaBar M) Cδ L Wz (twoW M hs.order i ω ξ)
                (twoG M n L m i.1.1 ω ξ) ≤ Y₁ ω * ENNReal.ofReal (vecNorm ξ) ∧
              ∀ (x : Vec d) (l : ℤ), l ≤ L → cube x l ⊆ Wz →
                sizeDelta (sigmaBar M) l (cube x l) (twoG M n L m i.1.1 ω ξ) ≤
                  𝔇 ω * ENNReal.ofReal (vecNorm ξ) * decay L l) ∧
          ∀ (f : H1Function Wz) (g₀ : Vec d → Vec d) (𝔡 : ℝ≥0∞),
            MemVectorL2 Wz g₀ → IsDivFormWeakSolutionOn (coeffField M.nu L ω) Wz f g₀ →
            (∀ (x : Vec d) (l : ℤ), l ≤ L → cube x l ⊆ Wz →
              sizeDelta (sigmaBar M) l (cube x l) g₀ ≤ 𝔡 * decay L l) →
            ∀ (x : Vec d) (l : ℤ), l ≤ L' → cube x l ⊆ W' →
              sizeDelta (sigmaBar M) l (cube x l)
                  (fun y ↦ (f y - volumeAverage W' f) • bandForcing ω L L' y) ≤
                𝔇' ω * (ENNReal.ofReal (cubeOscillation (cube (latticePt n i.1.2) (L' + 1))
                  (L' + 1) f) + 𝔡) * decay L' l) →
      -- the conclusion of part (c)
      (∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
        MemVectorL2 Wz (twoG M n L m i.1.1 ω ξ) ∧ MemVectorL2 W' (twoG' M hs.order i ω ξ) ∧
        (∃ F : H1Function Wz, F.toFun =ᵐ[volume.restrict Wz] twoW M hs.order i ω ξ ∧
          IsDivFormWeakSolutionOn (coeffField M.nu L ω) Wz F (twoG M n L m i.1.1 ω ξ)) ∧
        ∃ F : H1Function W', F.toFun =ᵐ[volume.restrict W'] twoW' M hs.order i ω ξ ∧
          IsDivFormWeakSolutionOn (coeffField M.nu L' ω) W' F (twoG' M hs.order i ω ξ)) ∧
      ∃ Y' : (ℤ → ShellField d) → ℝ≥0∞,
        (∀ (Wr : Window d) (T : Finset ℤ), (Wr.rot : Mat d) = 1 → Wr.centre = latticePt n i.1.2 →
          Wr.scale = L' → IsRoot h Nstar Wr L T →
          (∃ b₁ b₂ : ℝ≥0∞, b₁ + b₂ ≤ ENNReal.ofReal (C * p * γ) ∧
            IsAdmissibleAtRoot M CX δcnt ε₀ h T Wr L s₀ rs Ct p D aStar Y'
              fun q ↦ if q = ENNReal.ofReal (qs * p) then b₁
                else if q = ENNReal.ofReal (2 * qs * p) then b₂ else ⊤) ∧
          ∀ X : (ℤ → ShellField d) → ℝ≥0∞, Measurable[sigmaGT M L'] X →
            IsAdmissibleAtRoot M CX δcnt ε₀ h T Wr L s₀ rs Ct p D aStar (fun ω ↦ X ω * Y' ω)
              fun q ↦ if q = ENNReal.ofReal (qs * p) then
                  ENNReal.ofReal (C * p * γ) *
                    eLpNorm X (ENNReal.ofReal (2 * qs * p)) (completedLaw M)
                else ⊤) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d,
          normalizedSize (sigmaBar M) Cδ L' W' (twoW' M hs.order i ω ξ)
              (twoG' M hs.order i ω ξ) ≤
            Y' ω * ENNReal.ofReal (vecNorm ξ) := by
  set Ns := max 1 Nstar with hNs
  obtain ⟨E₀d, Hd⟩ := two_descent d hd hcstar hκ hε₀ hδcnt hCX J0 Ns (s₀ := s₀) (cT := cT)
    (le_max_left _ _) ⟨hs₀, hs₀'⟩ hcT
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hsl : 0 < s₀ * Real.log 3 := mul_pos hs₀ hlog
  -- the descent is used at the smaller powers `N / 8`, `D / 8`
  set K := max ((E₀d + max 1 (20 * Real.log 3 / κ)) / (s₀ * Real.log 3))
    (4 * max (E₀d * κ / Real.log 3 + 20) (E₀d / Real.log 3 + 2)) with hK
  refine ⟨8 * (max K 0 + 1) * (s₀ * Real.log 3), fun Estar N D hE hN1 hN2 hD ↦ ?_⟩
  have hNbig : 8 * (max K 0 + 1) < (N : ℝ) := by
    refine lt_of_mul_lt_mul_right ?_ hsl.le
    rw [← mul_assoc (N : ℝ)]
    have : (0 : ℝ) < max 1 (20 * Real.log 3 / κ) := lt_max_of_lt_left one_pos
    linarith only [hE, hN1, this]
  have hN8 : K < ((N / 8 : ℕ) : ℝ) := by
    have h : (N : ℝ) ≤ 8 * ((N / 8 : ℕ) : ℝ) + 7 := by
      exact_mod_cast (show N ≤ 8 * (N / 8) + 7 by omega)
    linarith only [h, hNbig, le_max_left K 0]
  have hNpos : 8 < N := by
    exact_mod_cast (show (8 : ℝ) < N by linarith only [hNbig, le_max_right K 0])
  obtain ⟨Cfr, -, Hd⟩ := Hd E₀d (N / 8) (D / 8) le_rfl
    (by
      have h := (le_max_left _ _).trans_lt hN8
      rw [div_lt_iff₀ hsl, ← mul_assoc] at h
      exact h)
    (by
      have h := (le_max_right _ _).trans_lt hN8
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm]
      exact h)
    (by omega)
  refine ⟨max Cfr 1, le_max_right _ _, fun Ct hCt CA hCA ↦ ?_⟩
  have hCt1 : 1 ≤ Ct := (le_max_right _ _).trans hCt
  set qs : ℝ := 16 * ((D : ℝ) + 3) with hqs
  have hqs1 : 1 ≤ qs := by
    have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    linarith only [this, hqs]
  set Q : ℝ := 8 * qs with hQ
  have hQ1 : 1 ≤ Q := by linarith only [hqs1, hQ]
  obtain ⟨Cd, cd, hCd, hcd, Hd⟩ := Hd (Ct := Ct) (Q := Q) ((le_max_left _ _).trans hCt) hQ1
  obtain ⟨K₁, hK₁, Hsize⟩ := two_c_size (d := d) hd
  obtain ⟨CE, ce, hCE, hce, He⟩ := exists_two_window_error_expansion d hd hcstar hκ Ns
    (s₀ := s₀) (cT := cT) (Ct := Ct) ⟨hs₀, hs₀'⟩ hcT hCt1
  obtain ⟨δ, hδ, -, Hδ⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ.1 0
    (a := 1 / 2) (by norm_num) 2 (show 0 < ce / (2 * Q) from div_pos hce.1 (by positivity))
  set a := max 1 Cd with ha
  set G := CE * Real.sqrt (2 * Q) with hG
  have hG0 : 0 ≤ G := mul_nonneg (zero_le_one.trans hCE) (Real.sqrt_nonneg _)
  have hCd0 : 0 ≤ Cd := zero_le_one.trans hCd
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha0 : 0 ≤ a := zero_le_one.trans ha1
  set Cp := 2 * CA * (a + Cd + K₁ * Cd * (G + 2 * G ^ 2)) +
    Cδ * (a * CA + CA * (2 * CA * Cd + CA)) with hCp
  have hCδ0 : 0 ≤ Cδ := zero_le_one.trans hCδ
  have hCp0 : 0 ≤ Cp := by
    have := hK₁.le
    positivity
  refine ⟨max 1 (2 * Cp), min cd ce, le_max_left _ _,
    ⟨lt_min hcd.1 hce.1, (min_le_left _ _).trans hcd.2⟩, fun c hc ↦ ?_⟩
  obtain ⟨γd, hγd, Hd⟩ := Hd c ⟨hc.1, hc.2.trans (min_le_left _ _)⟩
  obtain ⟨γe, hγe, He⟩ := He c ⟨hc.1, hc.2.trans (min_le_right _ _)⟩
  refine ⟨min (min γd γe) δ, ⟨lt_min (lt_min hγd.1 hγe.1) hδ,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hγd.2⟩, ?_⟩
  intro γ p hr M hM hrot h rs qs' n h3 L' L m hs i Wz W' decay B hA
  obtain rfl : M.gamma = γ := hM.1
  have hγ : 0 < M.gamma := hr.1
  have hrd : (M.gamma, p) ∈ admissibleRange κ c γd :=
    ⟨hγ, hr.2.1.trans ((min_le_left _ _).trans (min_le_left _ _)), hr.2.2.1, hr.2.2.2⟩
  have hre : (M.gamma, p) ∈ admissibleRange κ c γe :=
    ⟨hγ, hr.2.1.trans ((min_le_left _ _).trans (min_le_right _ _)), hr.2.2.1, hr.2.2.2⟩
  have hγ256 : M.gamma ≤ 1 / 256 := hrd.2.1.trans hγd.2
  have hγ1 : M.gamma ≤ 1 := hγ256.trans (by norm_num)
  have hp : 2 ≤ p := hr.2.2.1
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hκ0 : 0 < κ := (by norm_num : (0 : ℝ) < 2 / 3).trans hκ.1
  have hh : (h : ℤ) = blockLength κ M.gamma :=
    Int.toNat_of_nonneg (by unfold blockLength; exact Int.ceil_nonneg (by positivity))
  have h4 : 4 ≤ h := by exact_mod_cast Range.four_le_block_length hγ hγ256 hκ.1 hh
  have hh0 : 0 < h := by omega
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  -- the orders of the range
  have hsmall := (Hδ M.gamma hγ (hr.2.1.trans (min_le_right _ _)) h hh).2
  rw [← Real.sqrt_eq_rpow, Real.rpow_ofNat] at hsmall
  have hrange : p ^ 2 * M.gamma * (h : ℝ) ≤ c ^ 2 := by
    have hpbound := hr.2.2.2
    change p ≤ c * (M.gamma * (blockLength κ M.gamma : ℝ)) ^ (-(1 / 2) : ℝ) at hpbound
    rw [← hh, Int.cast_natCast, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (by positivity))] at hpbound
    have hsq := pow_le_pow_left₀
      (show 0 ≤ p * Real.sqrt (M.gamma * (h : ℝ)) by positivity) hpbound 2
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc] at hsq
    exact hsq
  have hpγ := Range.mul_gamma_le_range hγ.le hh0 hc.1.le
    ((hc.2.trans (min_le_left _ _)).trans hcd.2) hrange
  have hpγsmall : p * M.gamma ≤ Real.sqrt M.gamma :=
    hpγ.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      hh1 (by norm_num)))
  have hpγ1 : p * M.gamma ≤ 1 := hpγsmall.trans (Real.sqrt_le_one.2 hγ1)
  have horders : 2 * (Q * p) ≤ ce / (M.gamma * (h : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity), show 2 * (Q * p) * (M.gamma * (h : ℝ) ^ 2) =
      (2 * Q) * (p * M.gamma * (h : ℝ) ^ 2) by ring]
    have h' := (mul_le_mul_of_nonneg_right hpγsmall (sq_nonneg (h : ℝ))).trans hsmall
    exact (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 2 * Q)).trans_eq (by field_simp)
  set s := Real.sqrt (p * M.gamma) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hpγ1
  have hts : Real.sqrt M.gamma ≤ s :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_left hγ.le (by linarith only [hp]))
  have hs2 : s ^ 2 = p * M.gamma := Real.sq_sqrt (mul_nonneg hp0 hγ.le)
  -- the configuration with `h₃ = 0`
  have hNstar : Ns = Nstar := by
    refine max_eq_right (Nat.one_le_iff_ne_zero.2 fun h0 ↦ ?_)
    have h1 := hs.2.2.2.2.2.2.2.2
    have h2 := hs.1
    have h5 := hs.2.1
    rw [h0, Nat.cast_zero, zero_mul] at h1
    omega
  have hs₃ : IsTwoScales n h J0 Nstar 0 L' L m := by
    obtain ⟨h1, h2, h3', h4', h5, h6, -, h8, h9⟩ := hs
    refine ⟨h1, h2, h3', h4', h5, h6, Or.inl rfl, ?_, ?_⟩
    · omega
    · omega
  have hgap : (h : ℤ) ≤ L - L' := hs.2.2.2.2.1
  have hL4 : L' + 4 ≤ L := by omega
  obtain ⟨Yf, Ys, hYf, hYs, Hpt⟩ := Hd (p := p) hrd M hM hrot h hh n L' L m 0
    (hNstar.symm ▸ hs₃) i.1 i.2
  -- the equations
  refine ⟨ae_of_all _ fun ω ξ ↦ ?_, ?_⟩
  · have H := two_level_remainders d M n L' L m hs.order i ω ξ
    have hL2 := two_c_memL2 M hs.order i ω ξ
    exact ⟨hL2.1, hL2.2, H.2.1, H.2.2.2⟩
  obtain ⟨Y₁, DD, DD', hadm, hae⟩ := hA
  set e := fun ω ↦ ENNReal.ofReal (cubeError M (1 / 16) (latticePt n i.1.2) L' L' ω) with he
  refine ⟨fun ω ↦ (ENNReal.ofReal (a * Real.sqrt M.gamma) + Ys ω +
      ENNReal.ofReal K₁ * (Yf ω * (e ω + 2 * (e ω * e ω)))) * (Y₁ ω + DD ω) +
    ENNReal.ofReal Cδ * (ENNReal.ofReal (a * Real.sqrt M.gamma) * DD ω +
      DD' ω * (Yf ω * (Y₁ ω + DD ω) + DD ω)), ?_, ?_⟩
  swap
  · filter_upwards [hae] with ω hω
    exact Hsize M n L' L m hs.order i hL4 M.gamma Cδ a Cd hγ ha1 (le_max_right _ _) hCδ0
      (two_c_decay hκ.1 hγ hγ256 hh hgap) ω (Y₁ ω) (DD ω) (DD' ω) (Yf ω) (Ys ω) hω.1 hω.2
      (L' - (0 : ℕ)) (Hpt ω)
  intro Wr T hR hcentre hscale hroot
  obtain ⟨h₁, hD₁, h'⟩ := hadm Wr T hR hcentre hscale hroot
  have hrootN : IsRoot h Ns Wr L T := hNstar.symm ▸ hroot
  obtain ⟨m₁, ι₁, _, E₁, i₁, n₁⟩ := two_c_unpack h₁
  obtain ⟨mD, ι₂, _, ED, iD, nD⟩ := two_c_unpack hD₁
  obtain ⟨m', ι₃, _, E', i', n'⟩ := two_c_unpack h'
  obtain ⟨mf, ι₄, _, Ef, if', nf⟩ := two_c_unpack (hYf.2 Wr hscale hR L T hrootN)
  obtain ⟨ms, ι₅, _, Es, is', ns⟩ := two_c_unpack (hYs.2 Wr hscale hR L T hrootN)
  have hNh : (0 : ℤ) ≤ (Ns : ℤ) * h := by positivity
  obtain ⟨ι₆, hι₆, Ee, iE, nE⟩ := He hre M hM hrot Wr hR L T hrootN (latticePt n i.1.2) L' L'
    (by rw [← hcentre]; exact Wr.centre_mem) hscale.le (by change _ ≤ _ + (Ns : ℤ) * h + 10; omega)
    le_rfl (1 / 16) ⟨hs₀'.trans (by norm_num), by norm_num⟩ CX δcnt ε₀
  let : Countable ι₆ := hι₆
  have hR' : (0 : ℝ) ≤ Q * p := mul_nonneg (zero_le_one.trans hQ1) hp0
  set q := ENNReal.ofReal (2 * qs * p) with hq
  have hqsp : 1 ≤ qs * p := one_le_mul_of_one_le_of_one_le hqs1 (by linarith only [hp])
  have hq1 : 1 ≤ q := by
    rw [hq, ENNReal.one_le_ofReal, mul_assoc]
    linarith only [hqsp]
  have h4q : 4 * q = ENNReal.ofReal (Q * p) := by
    rw [hq, ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), hQ]
    congr 1
    ring
  have h8q : 4 * (2 * q) = ENNReal.ofReal (2 * (Q * p)) := by
    rw [mul_left_comm, h4q, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul zero_le_two]
  have hQp1 : 1 ≤ Q * p := one_le_mul_of_one_le_of_one_le hQ1 (by linarith only [hp])
  have hB : B (4 * q) = ENNReal.ofReal (CA * s) := ite_eq_left h4q
  have hOB : ∀ b : ℝ, AnomalousScaling.Interfaces.orderBound Q p b (4 * q) = ENNReal.ofReal b := fun b ↦
    ite_eq_left (by rw [h4q]; exact ⟨ENNReal.one_le_ofReal.2 hQp1, le_rfl⟩)
  have hEn : ∀ r : ℝ, Q * p ≤ r → r ≤ 2 * (Q * p) →
      Ee.norm CX (radiusProfile Ct p M.gamma rs) (ENNReal.ofReal r) ≤ ENNReal.ofReal (G * s) := by
    intro r hr1 hr2
    refine (nE r ⟨hQp1.trans hr1, hr2.trans horders⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmax : max p r ≤ (2 * Q) * p :=
      max_le (le_mul_of_one_le_left hp0 (by linarith only [hQ1]))
        (hr2.trans_eq (by ring))
    have hsqrt := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmax hγ.le)
    rw [mul_assoc (2 * Q), Real.sqrt_mul (by positivity : 0 ≤ 2 * Q)] at hsqrt
    rw [hG, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsqrt (zero_le_one.trans hCE)
  have hD4096 : 4096 ≤ D := by omega
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨ι, hι, E, iE', nE'⟩ := two_c_majorant (outsideSigma_le_completedSigma M Wr)
    E₁ ED E' Ef Es Ee (δA := D / 4 / 16) (δf := D / 8 / 16) (D := D / 16) (by omega)
    i₁ iD i' if' is' (fun j ↦ (iE j).1) CX (radiusProfile Ct p M.gamma rs) (q := q) hq1 hqt
    (a := a) (K := K₁) (Cδ := Cδ) (A := CA) (F := Cd) (G := G) (s := s) ha0 hK₁.le hCδ0 hCA hCd0
    hG0 hs0 hs1 (t := Real.sqrt M.gamma) hts (Real.sqrt_nonneg _)
    ((n₁ _).trans hB.le) ((nD _).trans hB.le) ((n' _).trans hB.le)
    ((nf _).trans (hOB _).le) ((ns _).trans (hOB _).le)
    (h8q ▸ hEn _ (by linarith only [hR']) le_rfl)
    (h4q ▸ hEn _ le_rfl (by linarith only [hR']))
  let : Countable ι := hι
  have hEbound : E.norm CX (radiusProfile Ct p M.gamma rs) q ≤
      ENNReal.ofReal (max 1 (2 * Cp) * p * M.gamma / 2) := by
    refine nE'.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hCp, hs2]
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 (2 * Cp)) (mul_nonneg hp0 hγ.le)
    linarith only [h]
  have hidx : ∀ j, (E.index j).Admissible D aStar := fun j ↦
    ⟨(iE' j).1.trans (Nat.div_le_self _ _), (iE' j).2.1.trans (by omega), (iE' j).2.2⟩
  have hpow : ∀ j, ((E.power 15).index j).Admissible D aStar := fun j ↦ by
    have H := E.admissible_power iE' 15 j
    exact ⟨H.1.trans (by omega), H.2.1.trans (by omega), H.2.2⟩
  have hem : Measurable e :=
    (two_window_cubeError_measurable M (by norm_num) _ L' L' le_rfl).ennreal_ofReal
  have hYm : AEMeasurable (fun ω ↦ (ENNReal.ofReal (a * Real.sqrt M.gamma) + Ys ω +
        ENNReal.ofReal K₁ * (Yf ω * (e ω + 2 * (e ω * e ω)))) * (Y₁ ω + DD ω) +
      ENNReal.ofReal Cδ * (ENNReal.ofReal (a * Real.sqrt M.gamma) * DD ω +
        DD' ω * (Yf ω * (Y₁ ω + DD ω) + DD ω))) M.P.toMeasure := by
    have hem' := hem.aemeasurable (μ := M.P.toMeasure)
    fun_prop
  have hb : ENNReal.ofReal (max 1 (2 * Cp) * p * M.gamma / 2) +
      ENNReal.ofReal (max 1 (2 * Cp) * p * M.gamma / 2) =
        ENNReal.ofReal (max 1 (2 * Cp) * p * M.gamma) := by
    have h0 : 0 ≤ max 1 (2 * Cp) * p * M.gamma / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hp0) hγ.le)
        zero_le_two
    rw [← ENNReal.ofReal_add h0 h0, add_halves]
  have hq' : ENNReal.ofReal (qs * p) ≤ q := by
    rw [hq, mul_assoc]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hqsp])
  refine ⟨⟨_, _, hb.le, hYm, ι, hι, E, hidx, hpow, fun r ↦ ?_⟩, fun X hX ↦ ?_⟩
  · dsimp only
    split_ifs with h1 h2
    · change r = ENNReal.ofReal (qs * p) at h1
      rw [h1]
      exact (E.norm_mono _ _ hq').trans hEbound
    · change r = q at h2
      rw [h2]
      exact hEbound
    · exact le_top
  have hXo : Measurable[outsideSigma M Wr] X := by
    refine hX.mono ?_ le_rfl
    rw [← hscale]
    exact le_sup_left
  have hXm : AEMeasurable X M.P.toMeasure :=
    NullMeasurable.aemeasurable (μ := M.P.toMeasure)
      (hXo.mono (outsideSigma_le_completedSigma M Wr) le_rfl)
  refine ⟨hXm.mul hYm, ι, hι, E.mulOutside hXo, hidx, fun j ↦ ?_, fun r ↦ ?_⟩
  · have H := (E.mulOutside hXo).admissible_power iE' 15 j
    exact ⟨H.1.trans (by omega), H.2.1.trans (by omega), H.2.2⟩
  · dsimp only
    split_ifs with h1
    swap
    · exact le_top
    change r = ENNReal.ofReal (qs * p) at h1
    have h2q : q = 2 * ENNReal.ofReal (qs * p) := by
      rw [hq, mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    have : ENNReal.HolderTriple q q (ENNReal.ofReal (qs * p)) := ⟨by
      rw [h2q, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← add_mul,
        ENNReal.inv_two_add_inv_two, one_mul]⟩
    rw [h1]
    refine (E.norm_mulOutside_le hXo (outsideSigma_le_completedSigma M Wr) _ _
      (p := q) (q := q) (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hqsp)) hqt hqt).trans ?_
    rw [mul_comm]
    refine mul_le_mul' (hEbound.trans ?_) le_rfl
    rw [← hb]
    exact le_self_add

end AnomalousScaling.TwoLevel
