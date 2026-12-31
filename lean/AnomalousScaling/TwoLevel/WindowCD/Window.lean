module

public import AnomalousScaling.Interfaces.TwoLevelChain
import AnomalousScaling.TwoLevel.WindowCD.RootExpansion
import AnomalousScaling.TwoLevel.WindowAB.Bounds

/-!
# Solutions with affine data

AZ Lemma 9.5 (`l.two.window`, 09:251–270), parts (a)–(d), in the form of the interface
`AnomalousScaling.Interfaces.twoWindowStmt`. Parts (a) and (b) are `exists_two_window_ab`; the variable `Y⁰`
of parts (c) and (d) is built from its box variable, the errors of the lattice cubes, and the
inverse-ellipticity sum of `t.root.expansion`(b), taken over the scales `l ≤ c' - 2`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Interfaces
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem twoCD_admissible_mono [NeZero d] {M : ABKModel d} {CX δcnt ε₀ : ℝ} {h : ℕ}
    {T : Finset ℤ} {V : Window d} {cV : ℤ} {s₀ rs Ct p : ℝ} {D D' a : ℕ}
    {Y : (ℤ → ShellField d) → ℝ≥0∞} {B B' : ℝ≥0∞ → ℝ≥0∞}
    (H : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B) (hD : D ≤ D')
    (hB : ∀ q, B q ≤ B' q) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D' a Y B' := by
  obtain ⟨hm, ι, hι, E, hE, hP, hn⟩ := H
  exact ⟨hm, ι, hι, E, fun j ↦ ⟨(hE j).1.trans hD, (hE j).2⟩,
    fun j ↦ ⟨(hP j).1.trans hD, (hP j).2⟩, fun q ↦ (hn q).trans (hB q)⟩

private theorem twoCD_orderBound_mono {Q p b b' : ℝ} (hQ : 1 ≤ Q) (hp : 0 ≤ p) (hb : b ≤ b')
    (q : ℝ≥0∞) :
    (if q ∈ Set.Icc 1 (ENNReal.ofReal (2 * Q * p)) then ENNReal.ofReal b else ⊤) ≤
      orderBound Q p b' q := by
  unfold orderBound
  by_cases h : q ∈ Set.Icc 1 (ENNReal.ofReal (Q * p))
  · have h' : q ∈ Set.Icc 1 (ENNReal.ofReal (2 * Q * p)) :=
      ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by linarith only [hQ]) hp))⟩
    rw [ite_eq_left h, ite_eq_left h']
    exact ENNReal.ofReal_le_ofReal hb
  · rw [ite_eq_right h]
    exact le_top

/-- **Lemma `l.two.window`** (AZ Lemma 9.5 (a)–(d), `09:251-270`): solutions with affine data. -/
theorem two_window : twoWindowStmt := by
  intro d _ hd cstar κ hcstar hκ ε₀ δcnt CX _ _ _ Nstar s₀ cT _ hs₀ hcT
  let Ec : ℝ := (2 + (d : ℝ)) * Nstar
  refine ⟨Ec + 2, fun Estar N D hE hNs hN4 hD ↦ ⟨1, le_rfl, fun {Ct Q} hCt hQ ↦ ?_⟩⟩
  have hκ0 : 0 < κ := by linarith only [hκ.1]
  have hlog3 : Real.log 3 ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (three_pos (α := ℝ))]
  have hlog30 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hEc : 0 ≤ Ec := by dsimp only [Ec]; positivity
  -- `(a)`, `(b)` are used with `N - 1`, which leaves room for the degree of `(1 + 𝒲)^{1/2}`
  have hN9 : 8 < N := by
    have h1 : 0 ≤ Estar / Real.log 3 := div_nonneg (by linarith only [hE, hEc]) hlog30.le
    have h2 := (le_max_right _ _).trans_lt hN4
    have : (8 : ℝ) < N := by linarith only [h1, h2]
    exact_mod_cast this
  obtain ⟨N', rfl⟩ : ∃ N' : ℕ, N = N' + 1 := ⟨N - 1, by omega⟩
  push_cast at hNs hN4
  have hNs' : Ec + max 1 (20 * Real.log 3 / κ) < N' * s₀ * Real.log 3 := by
    have h : s₀ * Real.log 3 ≤ 2 := by
      have := mul_le_mul (hs₀.2.trans (show (1 / 32 : ℝ) ≤ 1 by norm_num)) hlog3 hlog30.le
        zero_le_one
      linarith only [this]
    linarith only [hNs, hE, h]
  have hN4' : max (Ec * κ / Real.log 3 + 20) (Ec / Real.log 3 + 2) < (N' : ℝ) / 4 := by
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hN4
    have e1 : Ec * κ / Real.log 3 + 1 / 4 ≤ Estar * κ / Real.log 3 := by
      rw [div_add' _ _ _ hlog30.ne', div_le_div_iff_of_pos_right hlog30]
      have h := mul_le_mul_of_nonneg_right (show Ec + 2 ≤ Estar from hE) hκ0.le
      nlinarith only [h, hκ.1, hlog3]
    have e2 : Ec / Real.log 3 + 1 / 4 ≤ Estar / Real.log 3 := by
      rw [div_add' _ _ _ hlog30.ne', div_le_div_iff_of_pos_right hlog30]
      linarith only [show Ec + 2 ≤ Estar from hE, hlog3]
    exact max_lt (by linarith only [h1, e1]) (by linarith only [h2, e2])
  have hN'1 : 1 ≤ N' := by omega
  obtain ⟨Cab, cab, hCab, hcab, HAB⟩ := exists_two_window_ab d hd hcstar hκ Nstar
    (s := 1 / 4) (θ := 3 / 4) (Q := 2 * Q) (Estar := Ec) (by norm_num) le_rfl hs₀
    (hs₀.2.trans (by norm_num)) hcT hCt (by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_lt_comm₀ (by positivity)
        (by norm_num), Real.lt_sqrt (by norm_num)]
      norm_num) (by norm_num) (by linarith only [hQ]) le_rfl hN'1 hNs' hN4'
  obtain ⟨γc, tc, Cc, hγc, htc, hCc, Hc⟩ := exists_twoCD_gradient d hd hcstar.1
  obtain ⟨γd, Ad, hγd, hAd, Hd⟩ := exists_two_window_oscillation d hcstar.1
  obtain ⟨C0, cr, hC0, hcr, HRt⟩ := exists_twoCD_root d hd hcstar hκ Nstar hs₀ hcT hCt hQ
    (Estar := Ec) (by
      dsimp only [Ec]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_two) (Nat.cast_nonneg _))
    hN'1 hNs' hN4' hD hCab htc hCc (show 0 ≤ Ad by linarith only [hAd])
  let C := 1 + Cab + C0
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith only [hCab, hC0]
  have hCabC : Cab ≤ C := by dsimp only [C]; linarith only [hC0]
  have hC0C : C0 ≤ C := by dsimp only [C]; linarith only [hCab]
  let c₀ := min cab cr
  have hc₀ : c₀ ∈ Set.Ioc 0 1 := ⟨lt_min hcab.1 hcr.1, (min_le_left _ _).trans hcab.2⟩
  refine ⟨C, c₀, hC1, hc₀, fun c₁ hc₁ ↦ ?_⟩
  obtain ⟨γab, hγab, HAB⟩ := HAB c₁ ⟨hc₁.1, hc₁.2.trans (min_le_left _ _)⟩
  obtain ⟨γr, hγr, HRt⟩ := HRt c₁ ⟨hc₁.1, hc₁.2.trans (min_le_right _ _)⟩
  let γ₀ := min γab (min γr (min γc γd))
  have hγ₀ : 0 < γ₀ := lt_min hγab.1 (lt_min hγr (lt_min hγc hγd.1))
  refine ⟨γ₀, ⟨hγ₀, (min_le_left _ _).trans hγab.2⟩, ?_⟩
  intro γ p hr M hM hrot h hh n c c' mΞ zΞ _ hcc hcm hspanc hz Ξ rs adm
  obtain ⟨hab, h'⟩ := le_min_iff.1 (show γ ≤ γ₀ from hr.2.1)
  obtain ⟨hr', h'⟩ := le_min_iff.1 h'
  obtain ⟨hc', hd'⟩ := le_min_iff.1 h'
  have hrg {g : ℝ} (hg : γ ≤ g) : (γ, p) ∈ admissibleRange κ c₁ g := ⟨hr.1, hg, hr.2.2⟩
  have hhdef : (blockLength κ γ).toNat = h := by rw [← hh, Int.toNat_natCast]
  have hγ : 0 < γ := hr.1
  have hp : 2 ≤ p := hr.2.2.1
  have hp0 : 0 ≤ p := by linarith only [hp]
  obtain ⟨hh1, _, hNR, HY⟩ := HRt γ p (hrg hr') h hh
  have hspan : mΞ - c' ≤ (Nstar : ℤ) * h := by omega
  obtain ⟨j₀, hj₀⟩ := hz
  have hz' : zΞ = (3 : ℝ) ^ (c' - 2) • fun a ↦ (j₀ a : ℝ) := hj₀
  have hγspan : γ * ((mΞ : ℝ) - c) ≤ 1 := by
    have h1 : (mΞ : ℝ) - c ≤ (Nstar : ℝ) * h := by exact_mod_cast hspanc
    exact (mul_le_mul_of_nonneg_left h1 hγ.le).trans hNR
  -- (a), (b)
  have HABM := HAB (hrg hab) M hM hrot
  dsimp only at HABM
  rw [hhdef] at HABM
  obtain ⟨χ, Yn, Yθ, Yb, Hdet, Hadm⟩ := HABM zΞ mΞ c' hcm hspan ⟨j₀, hz'⟩
  have hgridpt (j : Fin d → ℤ) :
      latticePt (c' - 2) j = zΞ + (3 : ℝ) ^ (c' - 2) • fun a ↦ ((j - j₀) a : ℝ) := by
    funext a
    rw [hz']
    simp only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Int.cast_sub]
    ring
  have hmemgrid (j : Fin d → ℤ) (hj : latticePt (c' - 2) j ∈ Ξ) :
      j - j₀ ∈ cellIndex d (c' - 2) mΞ := by
    rw [hgridpt] at hj
    exact two_window_grid_centre_mem_iff.1 hj
  classical
  -- the variable `Y⁰`
  let β := ((Nstar : ℝ) * h + 1)⁻¹ * (Real.sqrt h)⁻¹
  have βpos : 0 < β := by
    have : (0 : ℝ) < h := by linarith only [hh1]
    dsimp only [β]
    positivity
  let Ecap := (d : ℝ) * Nstar
  let Y1 := twoCDGradient M zΞ c' mΞ Yb β tc Ecap h Cc
  let Y0 (ω : ℤ → ShellField d) := ENNReal.ofReal Ad *
    (Y1 ω * (1 + twoCDEllipticitySum M zΞ c' mΞ ω) ^ (1 / 2 : ℝ) + (1 + Yb ω))
  have hAd1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal Ad := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hAd])
  have hbox0 (ω) : 1 + Yb ω ≤ Y0 ω :=
    le_add_self.trans (le_mul_of_one_le_left' hAd1)
  have hY10 (ω) : Y1 ω ≤ Y0 ω := by
    have h1 : (1 : ℝ≥0∞) ≤ (1 + twoCDEllipticitySum M zΞ c' mΞ ω) ^ (1 / 2 : ℝ) :=
      ENNReal.one_le_rpow le_self_add (by norm_num)
    exact ((le_mul_of_one_le_right' h1).trans le_self_add).trans (le_mul_of_one_le_left' hAd1)
  refine ⟨χ, fun j ω ↦ if hj : j - j₀ ∈ cellIndex d (c' - 2) mΞ then Yn ⟨_, hj⟩ ω else 0,
    fun l j ω ↦ if hj : j - j₀ ∈ cellIndex d (c' - 2) mΞ then Yθ ⟨_, hj⟩ l ω else 0,
    Yb, Y0, ?_, ?_, ?_, ?_, hbox0, ?_⟩
  · intro V hV hVrot cV Tm hroot
    obtain ⟨h1, _, _, _⟩ := Hadm V hV hVrot cV Tm hroot CX δcnt ε₀ (4096 * N') 0 le_rfl
    exact twoCD_admissible_mono h1 (by omega) (twoCD_orderBound_mono hQ hp0
      (mul_le_mul_of_nonneg_right hCabC (Real.sqrt_nonneg _)))
  · intro j hj
    have hj' := hmemgrid j hj
    simp only [dite_eq_left hj']
    refine ⟨fun V hV hVrot cV Tm hroot ↦ ?_, fun l hl V hV hVrot cV Tm hroot ↦ ?_⟩
    · obtain ⟨_, h2, _, _⟩ := Hadm V hV hVrot cV Tm hroot CX δcnt ε₀ (4096 * N') 0 le_rfl
      refine twoCD_admissible_mono (h2 ⟨_, hj'⟩) (by omega) (twoCD_orderBound_mono hQ hp0 ?_)
      have h0 : (0 : ℝ) ≤ 1 + (mΞ : ℝ) - c' := by
        have : (c' : ℝ) ≤ mΞ := by exact_mod_cast hcm.le
        linarith only [this]
      rw [add_sub_assoc] at h0 ⊢
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCabC h0) (Real.sqrt_nonneg _)
    · obtain ⟨_, _, h3, _⟩ := Hadm V hV hVrot cV Tm hroot CX δcnt ε₀ (4096 * N') 0 le_rfl
      exact twoCD_admissible_mono (h3 ⟨_, hj'⟩ l hl) (by omega) (twoCD_orderBound_mono hQ hp0
        (mul_le_mul_of_nonneg_right hCabC (Real.sqrt_nonneg _)))
  · intro V hV hVrot cV Tm hroot
    obtain ⟨_, _, _, h4⟩ := Hadm V hV hVrot cV Tm hroot CX δcnt ε₀ (4096 * N') 0 le_rfl
    exact twoCD_admissible_mono h4 (by omega) (twoCD_orderBound_mono hQ hp0
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCabC (Nat.cast_nonneg _))
        (Real.sqrt_nonneg _)))
  · intro V hV hVrot cV Tm hroot
    obtain ⟨_, _, _, hbox⟩ := Hadm V hV hVrot cV Tm hroot CX δcnt ε₀ (4096 * N') 0 le_rfl
    have H := HY M hM hrot c' mΞ zΞ j₀ hcm hspan hz' V hV hVrot cV Tm hroot CX δcnt ε₀ Yb hbox
    refine twoCD_admissible_mono H le_rfl fun q ↦ ?_
    unfold orderBound
    split_ifs
    · exact ENNReal.ofReal_le_ofReal hC0C
    · exact le_rfl
  · -- the pointwise estimates
    intro ω e he u hu hbc f
    obtain ⟨Ha, Hloc, Hbox, Havg⟩ := Hdet ω e he u hu hbc
    have hc3 : ∀ j, latticePt (c' - 2) j ∈ Ξ → ∀ l, c' < l → l ≤ mΞ + 1 →
        ENNReal.ofReal ((sigmaBar M c) ^ (-(1 / 2 : ℝ)) * Real.sqrt M.nu *
          normalizedL2On (cube (latticePt (c' - 2) j) l ∩ Ξ) fun y ↦ vecNorm (u.grad y)) ≤
          Y1 ω := by
      intro j hj l hl _
      have hγM : M.gamma = γ := hM.1
      have H := Hc M (hγM.le.trans hc') (hγM.symm ▸ hM) ω zΞ mΞ c c' Nstar h β hcc hcm hspan
        (hγM.symm ▸ hγspan) βpos e he u hu hbc Yb Hbox ⟨j - j₀, hmemgrid j hj⟩ l hl
      rw [← hgridpt j] at H
      exact H
    refine ⟨Ha, ?_, Hbox, fun U i hU hUΞ l hl ↦ Havg U i l hU hUΞ hl,
      fun j hj l hl hlm ↦ (hc3 j hj l hl hlm).trans (hY10 ω), ?_⟩
    · intro j hj l hl U hU hf
      have hj' := hmemgrid j hj
      simp only [dite_eq_left hj']
      have key : ∀ y : Vec d, y = zΞ + (3 : ℝ) ^ (c' - 2) • (fun a ↦ ((j - j₀) a : ℝ)) →
          ∀ (hU : IsBox (cube y l ∩ Ξ) l) (hf : MemLp f 2 (volume.restrict (cube y l ∩ Ξ))),
          ENNReal.ofReal (cubeOscillation (cube y l ∩ Ξ) l f +
            vecNorm (affineSlope (cube y l ∩ Ξ) hU.affineDomain (hf.toLp f))) ≤
            Yn ⟨_, hj'⟩ ω ∧
          ENNReal.ofReal (affineExcessScaled l (cube y l ∩ Ξ) f) ≤ Yθ ⟨_, hj'⟩ l ω := by
        rintro y rfl hU hf
        exact Hloc ⟨_, hj'⟩ l hl hU hf
      exact key _ (hgridpt j) hU hf
    · intro j hj i k hci hik hkm
      have hbox : IsBox (cube (latticePt (c' - 2) j) k ∩ Ξ) (min k mΞ) := isBox_cube_inter hj k
      have hγM : M.gamma = γ := hM.1
      refine Hd γ hd' M hM ω zΞ (latticePt (c' - 2) j) mΞ c c' i k hj hcc hcm hci hik hkm u hu
        (Y1 ω) (Yb ω) (hc3 j hj) fun l hl ↦ ?_
      exact (Havg _ _ l hbox Set.inter_subset_right hl).2

end AnomalousScaling.TwoLevel
