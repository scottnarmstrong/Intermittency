module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Ext.Induct.Growth
import AnomalousScaling.Ext.Induct.Main
import AnomalousScaling.Ext.Range.Choice
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Frozen.tau_properties
import QuenchedIntermittency.Ext.Window.Residue

/-!
# The growth inputs of the window estimates, from the order one

AZ's growth law `AnomalousScaling.Pressure.pressure_growth` gives the hypotheses on the scale dependence of
`𝒮_p(m; n)` which the window estimates below the order two take: the almost monotonicity along a residue, and the
upper bound for the growth along a residue, Lemma 5.5(a) of *Quenched intermittency* as used in *The multifractal
structure*, `sections/06-pressure.tex:160`.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- Every order of a bounded range is admissible at small disorder. -/
theorem qwindow_order_le_two {κ c : ℝ} (hκ : 2 / 3 < κ) (hc : 0 < c) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, p ≤ 2 →
      p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨δ, hδ, H⟩ := Pressure.pressure_block_threshold hκ 0 hc
  refine ⟨min δ (1 / 256), ⟨lt_min hδ (by norm_num), min_le_right ..⟩, fun γ hγ hle p hp ↦ hp.trans ?_⟩
  obtain ⟨hh, -, -, -, h2⟩ := H γ hγ (hle.trans (min_le_left ..))
  rwa [← Int.cast_natCast, hh] at h2

/-- The condition `𝓗_K` of AZ is monotone in the constant. -/
theorem qwindow_almostMonotone_mono {d : ℕ} {M : ABKModel d} {n : ℤ} {e e' : Vec d} {p κ K K' : ℝ}
    {r : Fin (blockLength κ M.gamma).toNat} {b : ℕ} (hK : K ≤ K') (h : AlmostMonotone M n e e' p κ r K b) :
    AlmostMonotone M n e e' p κ r K' b := fun x y hxy hy ↦ by
  obtain ⟨hpos, hfin, h₀, h₁⟩ := h x y hxy hy
  exact ⟨hpos, hfin, h₀.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hK) le_rfl),
    h₁.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hK) le_rfl)⟩

/-- The condition `𝓗_{3/2}` of AZ on every residue, at every order of the pressure range. -/
theorem qwindow_almostMonotone (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ u : Vec d, vecNorm u = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n u u p κ r (3 / 2) b := by
  obtain ⟨_, c, _, _, γ₁, hc, -, -, hγ₁, hγ₁', H⟩ := Pressure.pressure_growth d hd cstar hcstar κ hκ
  obtain ⟨_, -, -, H⟩ := H 0 le_rfl
  refine ⟨min c 1, lt_min hc one_pos, min_le_right .., fun R ↦ ?_⟩
  obtain ⟨δ, hδ, HB⟩ := Pressure.pressure_block_threshold hκ.1 R hc
  refine ⟨min γ₁ δ, ⟨lt_min hγ₁ hδ, (min_le_left ..).trans hγ₁'⟩, ?_⟩
  rintro γ p ⟨hγ, hle, hp, hpc⟩ M hM hrot n hmol u hu r b a a' ha -
  obtain rfl := hM.1
  obtain ⟨hh, hh₁, hhR, -, -⟩ := HB _ hγ (hle.trans (min_le_right ..))
  obtain ⟨hstar, -, -, H⟩ := H _ hγ (hle.trans (min_le_left ..))
  have hhR' : ((blockLength κ M.gamma).toNat : ℝ) = blockLength κ M.gamma := by exact_mod_cast hh
  have hrange : p ≤ c * (M.gamma * (blockLength κ M.gamma).toNat) ^ (-(1 / 2 : ℝ)) := by
    refine hpc.trans ?_
    rw [← hhR']
    exact mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)
  have hρ : molecularRatio M.nu M.gamma cstar (n + 2) ≤ 1 :=
    hmol.trans ((div_le_one (by rw [← hhR']; linarith only [hh₁])).2 (hhR' ▸ hhR))
  have G := (H p hp hrange 1 zero_le_one (by linarith only [hstar]) M hM hrot n hρ u u hu hu).2.1 r a a' ha
  have hscale (i : ℕ) : n + 2 + (((r : ℕ) + i * (blockLength κ M.gamma).toNat : ℕ) : ℤ) =
      n + 2 + r + i * blockLength κ M.gamma := by
    rw [Nat.cast_add, Nat.cast_mul, hh]; ring
  simpa only [hscale, Nat.cast_zero, add_zero] using G

/-- An estimate whose premise `G` follows from the condition `𝓗_{3/2}` holds without the premise, on a smaller range. -/
theorem qwindow_discharge_growth (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {c : ℝ} (hc : 0 < c)
    {G P : ℝ → ABKModel d → ℝ → ℤ → Prop}
    (H : ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ → G γ M p n → P γ M p n)
    (hG : ∀ {γ : ℝ} {M : ABKModel d} {p : ℝ} {n : ℤ}, (∀ u : Vec d, vecNorm u = 1 →
        ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n u u p κ r (3 / 2) b) → G γ M p n) :
    ∃ c' : ℝ, 0 < c' ∧ c' ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ c' * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ → P γ M p n := by
  obtain ⟨ca, hca, hca₁, HA⟩ := qwindow_almostMonotone d hd hcstar hκ
  refine ⟨min c ca, lt_min hc hca, (min_le_right ..).trans hca₁, fun R hR ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, -, H⟩ := H R hR
  obtain ⟨γ₂, hγ₂, HA⟩ := HA R
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂.1, (min_le_right ..).trans hγ₂.2, ?_⟩
  intro γ hγ hle M hM hrot p hp hpc n hmol
  have hh : (0 : ℝ) ≤ blockLength κ γ :=
    Int.cast_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  exact H γ hγ (hle.trans (min_le_left ..)) M hM hrot p hp
    (hpc.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))) n hmol
    (hG (HA ⟨hγ, hle.trans (min_le_right ..), hp,
      hpc.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))⟩ M hM hrot n hmol))

private theorem qwindow_log_first_scale {a b T m C J K s p : ℝ} (ha : |a| ≤ C * p * s)
    (hb : |b - a - T| ≤ C * p * s + m) (hT : T ≤ p * (2 * J * s)) (hT₀ : 0 ≤ T)
    (hm : m ≤ C * (2 * (p * (2 * J * s)))) (hK : 0 ≤ K * p * s) :
    |b| ≤ (2 * C + 4 * J * C + 2 * J + K) * p * s := by
  obtain ⟨u₁, u₂⟩ := abs_le.1 hb
  obtain ⟨v₁, v₂⟩ := abs_le.1 ha
  have : 0 ≤ p * (2 * J * s) := hT₀.trans hT
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [u₁, u₂, v₁, v₂, hT, hT₀, hm, hK, this]

/-- The logarithmic growth along a residue, in the form of Lemma 5.5(a) with the defect of the clock and the block
errors collected in the factor `1 + C / h`. -/
theorem qwindow_residue_growth_le_two (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Cmol : ℝ, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e : Vec d, vecNorm e = 1 →
    ∀ (s t : ℤ) (hs : n + 2 ≤ s) (ht : n + 2 ≤ t), s ≤ t → blockLength κ γ ∣ t - s →
      structureFn M e p t n ht ≤ ENNReal.ofReal (Real.exp (C * Real.sqrt γ + Real.log 3 *
        (γ * growthExponent d p * (1 + C / blockLength κ γ)) * ((t - s : ℤ) : ℝ))) *
          structureFn M e p s n hs := by
  obtain ⟨J₀, c, C₁, _, γ₁, hc, hC₁, -, hγ₁, hγ₁', H⟩ := Pressure.pressure_growth d hd cstar hcstar κ hκ
  obtain ⟨_, -, -, H⟩ := H 0 le_rfl
  obtain ⟨-, γ₂, K, hγ₂, -, hK, HK⟩ := inner_smallest_scale d hd cstar hcstar
  let J := max 1 J₀
  let D := 2 * C₁ + 4 * J * C₁ + 2 * J + K
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast le_max_left 1 J₀
  have hJC : 0 ≤ (J : ℝ) * C₁ := by positivity
  have hD : 1 ≤ D := by dsimp only [D]; linarith only [hC₁, hK, hJ, hJC]
  let E := 6 * D + 4 * J + C₁
  have hE : 0 < E := by dsimp only [E]; linarith only [hD, hJ, hC₁]
  let C := 2 * ((d : ℝ) + 2) * E
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hEC : 2 * E ≤ C := by
    dsimp only [C]
    linarith only [hE, mul_nonneg hd₀ hE.le]
  refine ⟨C, by linarith only [hEC, hD, hJ, hC₁, show E = 6 * D + 4 * J + C₁ from rfl], fun R ↦ ?_⟩
  obtain ⟨δ, hδ, HB⟩ := Pressure.pressure_block_threshold hκ.1 R hc
  refine ⟨min (min γ₁ γ₂) (min δ ((8 * D)⁻¹ ^ 2)),
    ⟨lt_min (lt_min hγ₁ hγ₂) (lt_min hδ (by positivity)),
      ((min_le_left ..).trans (min_le_left ..)).trans hγ₁'⟩, ?_⟩
  intro γ hγ hle p hp hp₂ M hM hrot n hmol e he s t hs ht hst hdvd
  simp only [le_min_iff] at hle
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hle
  obtain ⟨hh, hh₁, hhR, hh9, hrange⟩ := HB _ hγ h₃
  obtain ⟨hstar, -, -, H⟩ := H _ hγ h₁
  have hβ := (HK γ hγ h₂ M hM hrot).1.1
  generalize (blockLength κ γ).toNat = h at hh hh₁ hhR hh9 hrange hstar H
  have hhr : (blockLength κ γ : ℝ) = h := by rw [← hh, Int.cast_natCast]
  have hh₀ : 0 < h := by exact_mod_cast (zero_lt_one.trans_le hh₁)
  rw [hhr] at hmol ⊢
  rw [← hh] at hdvd
  have hρ := hmol.trans ((div_le_one (zero_lt_one.trans_le hh₁)).2 hhR)
  obtain ⟨hinit, hmono, hstep, hy, hdepth⟩ := H p hp (hp₂.trans hrange) 1 zero_le_one
    (by linarith only [hstar]) M hM hrot n hρ e e he he
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hA := Constants.growthExponent_bounds_of_one_le d hp
  have hA₀ : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  have hAp : growthExponent d p ≤ p := hA.2.1.trans (by nlinarith only [hp₀, hp₂])
  have hτ := (tau_properties cstar hcstar γ ⟨hγ, h₁.trans hγ₁'⟩ M.nu M.nu_pos).2.1
  have hτ₀ (l : ℤ) (g : ℕ) : 0 ≤ tau M.nu γ cstar l g := by
    have := hcstar.1
    exact (by unfold molecularRatio; positivity : 0 ≤
      Real.log 3 * γ * g / (1 + molecularRatio M.nu γ cstar l)).trans (hτ l g).1
  have hlog : Real.log 3 ≤ 2 := Real.log_three_lt_d9.le.trans (by norm_num)
  have hsq := Real.sq_sqrt hγ.le
  have hγh : γ * h ≤ Real.sqrt γ := by
    have h1 : γ * (h : ℝ) ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh₁ (by norm_num)) hγ.le).trans hh9
    have h2 : Real.sqrt γ * h ≤ 1 := by
      refine le_of_sq_le_sq ?_ zero_le_one
      rwa [mul_pow, hsq, one_pow]
    calc γ * h = Real.sqrt γ * (Real.sqrt γ * h) := by rw [← mul_assoc, ← sq, hsq]
      _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) h2
  have hsmall : D * Real.sqrt γ ≤ 1 / 8 := by
    have h := Real.sqrt_le_sqrt h₄
    rw [Real.sqrt_sq (by positivity)] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    field_simp
  -- a scale is `n + 2 + (r + a h)` with `r < h`
  obtain ⟨r, a, rfl⟩ : ∃ (r : Fin h) (a : ℕ), s = n + 2 + ((r + a * h : ℕ) : ℤ) := by
    refine ⟨⟨(s - n - 2).toNat % h, Nat.mod_lt _ hh₀⟩, (s - n - 2).toNat / h, ?_⟩
    simp only [Nat.mod_add_div']
    omega
  obtain ⟨k, hk⟩ := hdvd
  have hk₀ : 0 ≤ k := nonneg_of_mul_nonneg_right (hk ▸ sub_nonneg.2 hst) (Int.natCast_pos.2 hh₀)
  lift k to ℕ using hk₀
  obtain rfl : t = n + 2 + ((r + (a + k) * h : ℕ) : ℤ) := by push_cast at hk ⊢; linarith only [hk]
  have hfirst (g : ℕ) (hg : (g : ℤ) ≤ J * blockLength κ γ) :
      0 < (structureFunction M n e e p (n + 2 + (g : ℤ))).toReal ∧
        |Real.log (structureFunction M n e e p (n + 2 + (g : ℤ))).toReal| ≤ D * p * Real.sqrt γ := by
    have hx (i : ℕ) := ENNReal.toReal_pos (hdepth i).1.ne' (hdepth i).2.1.ne
    refine ⟨hx g, ?_⟩
    have hg' : (g : ℝ) ≤ J * h := by rw [← hh] at hg; exact_mod_cast hg
    have hT : tau M.nu γ cstar (n + 2) g ≤ 2 * J * Real.sqrt γ := by
      calc _ ≤ Real.log 3 * γ * g := (hτ _ _).2
        _ ≤ 2 * γ * (J * h) := by gcongr
        _ = 2 * J * (γ * h) := by ring
        _ ≤ _ := by gcongr
    have hT₀ := hτ₀ (n + 2) g
    have hAT : growthExponent d p * tau M.nu γ cstar (n + 2) g ≤ p * (2 * J * Real.sqrt γ) :=
      mul_le_mul hAp hT hT₀ hp₀.le
    have hAh : C₁ * growthExponent d p / h * min ((1 + 1) * tau M.nu γ cstar (n + 2) g)
        (tau M.nu γ cstar (n + 2) g + 1 / 2 * Real.log (1 + 1)) ≤ C₁ * (2 * (p * (2 * J * Real.sqrt γ))) := by
      calc _ ≤ C₁ * growthExponent d p * ((1 + 1) * tau M.nu γ cstar (n + 2) g) :=
            mul_le_mul (div_le_self (by positivity) hh₁) (min_le_left ..)
              (le_min (by positivity) (add_nonneg hT₀ (by positivity))) (by positivity)
        _ = C₁ * (2 * (growthExponent d p * tau M.nu γ cstar (n + 2) g)) := by ring
        _ ≤ _ := by gcongr
    have hg₁ := (hdepth g).2.2.1
    rw [Real.log_div (hx g).ne' (hx 0).ne'] at hg₁
    exact qwindow_log_first_scale hinit hg₁ hAT (mul_nonneg hA₀ hT₀) hAh (by positivity)
  obtain ⟨hS₁, hS₁t, hS₂, hS₂t, hres⟩ := qwindow_residue_comparison_of_growth M hrot hcstar
    ⟨hγ, h₁.trans hγ₁'⟩ hp hp₂ hD hC₁ hh (le_max_left 1 J₀) hγh hsmall n e he r
    (fun i ↦ betaAt M (n + 2 + ((r + i * h : ℕ) : ℤ)))
    (fun i ↦ (hβ _).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [D]; linarith only [hC₁, hJ, hJC]) (Real.sqrt_nonneg _)))
    hfirst (fun i j hij ↦ by simpa only [Nat.cast_zero, add_zero] using hmono r i j hij)
    (fun i hi ↦ hstep r i ((le_max_right ..).trans hi))
    ((hy r).mono (Set.Ici_subset_Ici.2 (Nat.sub_le_sub_right (le_max_right ..) 1))) a (a + k)
    (Nat.le_add_right ..)
  have hgap : n + 2 + ((r + (a + k) * h : ℕ) : ℤ) - (n + 2 + ((r + a * h : ℕ) : ℤ)) = ((k * h : ℕ) : ℤ) := by
    push_cast; ring
  rw [hgap] at hres ⊢
  rw [Int.toNat_natCast] at hres
  have hclock := mul_le_mul_of_nonneg_left (hτ (n + 2 + ((r + a * h : ℕ) : ℤ)) (k * h)).2 hA₀
  have hA₂ := (div_le_iff₀ (show 0 < 2 * ((d : ℝ) + 2) by positivity)).1 hA.1
  have hlog₁ : 1 ≤ Real.log 3 :=
    (Real.le_log_iff_exp_le (by norm_num)).2 (Real.exp_one_lt_d9.le.trans (by norm_num))
  have herr : E * k * p ^ 2 * γ ≤ Real.log 3 * (γ * growthExponent d p * (C / h)) * ((k * h : ℕ) : ℝ) := by
    calc _ = (E * k * γ) * p ^ 2 := by ring
      _ ≤ (E * k * γ) * (growthExponent d p * (2 * ((d : ℝ) + 2))) := by gcongr
      _ = 1 * (γ * growthExponent d p * (C / h) * ((k * h : ℕ) : ℝ)) := by
        dsimp only [C]; push_cast; field_simp
      _ ≤ Real.log 3 * (γ * growthExponent d p * (C / h) * ((k * h : ℕ) : ℝ)) := by gcongr
      _ = _ := by ring
  have hroot : E * p * Real.sqrt γ ≤ C * Real.sqrt γ := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hEC) (Real.sqrt_nonneg _)
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hp₂ hE.le
  have hup := (abs_le.1 hres).2
  rw [Nat.cast_add, add_sub_cancel_left] at hup
  change _ ≤ E * p * Real.sqrt γ + E * k * p ^ 2 * γ at hup
  have hS₁' := ENNReal.toReal_pos hS₁.ne' hS₁t.ne
  rw [← ENNReal.ofReal_toReal hS₂t.ne, ← ENNReal.ofReal_toReal hS₁t.ne,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, Int.cast_natCast]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hS₁').1
    ((Real.log_le_iff_le_exp (div_pos (ENNReal.toReal_pos hS₂.ne' hS₂t.ne) hS₁')).1 ?_))
  linarith only [hup, hclock, herr, hroot]

/-- The change of scale of Proposition 6.3, Step 4, below the order two: over the insertion depth of the window
the structure function grows at most by the factor `e^{p/2}`. -/
theorem qwindow_forward_le_two (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) {C₆ : ℝ} (hC₆ : 0 ≤ C₆) (Cmol : ℝ) :
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e : Vec d, vecNorm e = 1 → ∀ l : ℤ,
      let h := blockLength κ γ
      let K : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉
      ∀ (hl' : n + 2 ≤ l - K * h) (hl : n + 2 ≤ l),
        structureFn M e p l n hl ≤ ENNReal.ofReal (Real.exp (p / 2)) * structureFn M e p (l - K * h) n hl' := by
  obtain ⟨C, hC, H⟩ := qwindow_residue_growth_le_two d hd hcstar hκ
  obtain ⟨γ₁, hγ₁, H⟩ := H Cmol
  obtain ⟨γ₂, hγ₂, -, HB⟩ := Range.exists_block_length_threshold hκ.1 1 one_pos 1
    (c' := (32 * (1 + C) * (1 + C₆))⁻¹) (by positivity)
  refine ⟨min γ₁ (min γ₂ ((4 * C)⁻¹ ^ 2)), ⟨lt_min hγ₁.1 (lt_min hγ₂ (by positivity)),
    (min_le_left ..).trans hγ₁.2⟩, ?_⟩
  intro γ hγ hle p hp hp₂ M hM hrot n hmol e he l h K hl' hl
  simp only [le_min_iff] at hle
  obtain ⟨h₁, h₂, h₃⟩ := hle
  have hhcast : ((h.toNat : ℕ) : ℤ) = h :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hhr : ((h.toNat : ℕ) : ℝ) = (h : ℝ) := by exact_mod_cast hhcast
  obtain ⟨hh₁, hγh⟩ := HB γ hγ h₂ h.toNat hhcast
  rw [hhr, Real.rpow_one, Real.rpow_one] at hγh
  rw [hhr] at hh₁
  have hh₀ : (0 : ℝ) < h := zero_lt_one.trans_le hh₁
  have hK : 0 ≤ K := zero_le_two.trans (le_max_left ..)
  have hKh : ((K * h : ℤ) : ℝ) ≤ 4 * (1 + C₆) * h := by
    have hK₁ : (K : ℝ) ≤ 2 + C₆ * p / h := by
      push_cast [K]
      exact max_le (le_add_of_nonneg_right (by positivity)) ((Int.ceil_lt_add_one _).le.trans (by linarith))
    have hdiv : C₆ * p / h ≤ C₆ * 2 := (div_le_self (by positivity) hh₁).trans (by gcongr)
    rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hK₁, hdiv, hC₆]) hh₀.le
  have hA₀ : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  have hAp : growthExponent d p ≤ p :=
    (Constants.growthExponent_bounds_of_one_le d hp).2.1.trans (by nlinarith only [hp, hp₂])
  have hroot : C * Real.sqrt γ ≤ 1 / 4 := by
    have h := Real.sqrt_le_sqrt h₃
    rw [Real.sqrt_sq (by positivity)] at h
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    field_simp
  have hmain : Real.log 3 * (γ * growthExponent d p * (1 + C / h)) * ((K * h : ℤ) : ℝ) ≤ p / 4 := by
    calc _ ≤ 2 * (γ * p * (1 + C)) * (4 * (1 + C₆) * h) := by
          have := div_le_self (zero_le_one.trans hC) hh₁
          have := Real.log_three_lt_d9.le.trans (show (1.0986122888 : ℝ) ≤ 2 by norm_num)
          have : (0 : ℝ) ≤ ((K * h : ℤ) : ℝ) := by
            rw [Int.cast_mul]; exact mul_nonneg (Int.cast_nonneg hK) hh₀.le
          gcongr
      _ = p / 4 * (32 * (1 + C) * (1 + C₆) * (γ * h)) := by ring
      _ ≤ p / 4 * (32 * (1 + C) * (1 + C₆) * (32 * (1 + C) * (1 + C₆))⁻¹) := by gcongr
      _ = _ := by rw [mul_inv_cancel₀ (by positivity), mul_one]
  have hgap : l - (l - K * h) = K * h := sub_sub_cancel ..
  have G := H γ hγ h₁ p hp hp₂ M hM hrot n hmol e he (l - K * h) l hl' hl
    (sub_le_self _ (mul_nonneg hK (by exact_mod_cast hh₀.le))) (by rw [hgap]; exact dvd_mul_left ..)
  simp only [hgap] at G
  exact G.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (by linarith only [hroot, hmain, hp]))) le_rfl)

end QuenchedIntermittency
