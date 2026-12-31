module

public import AnomalousScaling.TwoLevel.WindowCD.Gradient
public import AnomalousScaling.TwoLevel.WindowCD.Oscillation
import AnomalousScaling.TwoLevel.WindowCD.Expansion
import AnomalousScaling.TwoLevel.WindowAB.MomentRange
import AnomalousScaling.Root.ExpB.Estimate
import AnomalousScaling.Prelim.Pullback.Ellipticity
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic

/-!
# The expansion of `Y⁰` at a root

AZ (09:299-318): the variable `Y⁰` of parts (c) and (d) of `l.two.window` is admissible, given the
bound on the box variable of part (b). The inverse ellipticities come from `t.root.expansion`(b)
over the scales `l ≤ c' - 2`, the errors from the lattice-cube expansions.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Interfaces
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem twoCD_measurable_ellipticitySum [NeZero d] (M : ABKModel d) (z : Vec d)
    (c' m : ℤ) : Measurable (twoCDEllipticitySum M z c' m) := by
  refine Measurable.tsum fun l ↦ measurable_const.mul (.iSup fun y ↦ ?_)
  have hU := rotCube_isDomain (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) (y : Vec d) ((l : ℤ) + 1)
  have h := (measurable_ellipticity_of
    (A := fun ω : ℤ → ShellField d ↦ (coeffField M.nu m ω).toFun)
    M.nu_pos (one_mem (Matrix.orthogonalGroup (Fin d) ℝ))
    (fun ω i j ↦ (continuous_coeffField M.nu m ω).matrix_elem i j)
    (fun ω w i j ↦ coeffField_add_swap M.nu m ω w i j)
    (fun w _ i j ↦ (measurable_apply_entry w i j).comp (measurable_coeffField M.nu m))
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos m ω hU.2.1) (1 / 8) (.finite 2)).1
  exact (measurable_const.mul h.inv).ennreal_ofReal

/-- The orders at which the errors are used: `q ≤ P p`, with the logarithm of the grid size. -/
private theorem twoCD_orders {γ p a₀ P R q : ℝ} {h Nstar d : ℕ} (hp : 0 ≤ p)
    (hh : (1 : ℝ) ≤ h) (hPR : P ≤ R) (hlog : 1 + 2 * d * ((Nstar : ℝ) + 2) ≤ R)
    (hroom : R * (p + h) ≤ a₀ / (γ * (h : ℝ) ^ 2)) {m c' : ℤ} (hm : c' ≤ m)
    (hspan : m - c' ≤ (Nstar : ℤ) * h) (hq : q ≤ P * p) :
    q ≤ a₀ / (γ * (h : ℝ) ^ 2) ∧
      let r := max q (1 + (d : ℝ) * ((m : ℝ) - (c' - 2 : ℤ)) * Real.log 3)
      r ≤ a₀ / (γ * (h : ℝ) ^ 2) ∧ max p r ≤ R * (p + h) := by
  have hlog3 : Real.log 3 ≤ 2 := by
    linarith only [Real.log_le_sub_one_of_pos (three_pos (α := ℝ))]
  have hspan' : (m : ℝ) - (c' : ℝ) ≤ (Nstar : ℝ) * (h : ℝ) := by exact_mod_cast hspan
  have hnon : 0 ≤ (m : ℝ) - (c' - 2 : ℤ) := by
    push_cast
    have H : (c' : ℝ) ≤ m := by exact_mod_cast hm
    linarith only [H]
  have hlog' : 1 + (d : ℝ) * ((m : ℝ) - (c' - 2 : ℤ)) * Real.log 3 ≤ R * h := by
    calc
      _ ≤ 1 + (d : ℝ) * ((m : ℝ) - (c' - 2 : ℤ)) * 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog3 (mul_nonneg (Nat.cast_nonneg _) hnon))
      _ ≤ (1 + 2 * d * ((Nstar : ℝ) + 2)) * h := by
        push_cast
        have h1 : (m : ℝ) - (c' : ℝ) + 2 ≤ ((Nstar : ℝ) + 2) * h := by
          linarith only [hspan', hh]
        nlinarith only [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ d by positivity), hh]
      _ ≤ _ := mul_le_mul_of_nonneg_right hlog (by positivity)
  have hR1 : 1 ≤ R := le_trans (le_add_of_nonneg_right (by positivity)) hlog
  have hRq : q ≤ R * (p + h) :=
    hq.trans ((mul_le_mul_of_nonneg_right hPR hp).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg h))
        (zero_le_one.trans hR1)))
  have hr := max_le hRq (hlog'.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp)
    (zero_le_one.trans hR1)))
  exact ⟨hRq.trans hroom, hr.trans hroom,
    max_le ((le_add_of_nonneg_right (Nat.cast_nonneg h)).trans
      (le_mul_of_one_le_left (by positivity) hR1)) hr⟩

private theorem twoCD_sum_small {n h p γ α G B : ℝ} (hh : 2 ≤ h) (hp : 2 ≤ p) (hγ : 0 ≤ γ)
    (hn : 0 ≤ n) (hcard : n ≤ α) (hG : 0 ≤ G) (hGB : G ≤ B) :
    n * (α⁻¹ * (Real.sqrt h)⁻¹) * (G * Real.sqrt ((p + h) * γ)) ≤ B * Real.sqrt (p * γ) := by
  have hh0 : 0 < h := by linarith only [hh]
  have h1 : n * (α⁻¹ * (Real.sqrt h)⁻¹) ≤ (Real.sqrt h)⁻¹ := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (inv_nonneg.2 (Real.sqrt_nonneg _))
      (by rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ hcard (hn.trans hcard))
  have hbg : (Real.sqrt h)⁻¹ * Real.sqrt ((p + h) * γ) ≤ Real.sqrt (p * γ) := by
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hh0), ← Real.sqrt_mul hh0.le]
    refine Real.sqrt_le_sqrt ?_
    have Hph : p + h ≤ h * p := by
      nlinarith only [hh, hp, mul_nonneg (sub_nonneg.2 hh) (sub_nonneg.2 hp)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right Hph hγ
  calc
    _ ≤ (Real.sqrt h)⁻¹ * (G * Real.sqrt ((p + h) * γ)) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg hG (Real.sqrt_nonneg _))
    _ = G * ((Real.sqrt h)⁻¹ * Real.sqrt ((p + h) * γ)) := mul_left_comm ..
    _ ≤ B * Real.sqrt (p * γ) := mul_le_mul hGB hbg (by positivity) (hG.trans hGB)

/-- The families of `twoCDFamily` satisfy the hypotheses of `t.root.expansion`(b). -/
private theorem twoCD_family_hypotheses [NeZero d] (V : Window d) {z : Vec d} {c' m : ℤ}
    (hV : V.scale = c') (hcm : c' < m) (j₀ : Fin d → ℤ)
    (hz : z = (3 : ℝ) ^ (c' - 2) • fun a ↦ (j₀ a : ℝ)) :
    (∀ l ≤ c' + 1, ∀ x ∈ twoCDFamily z c' m l, l + 1 ≤ m - 1 ∧
      ∃ k : Fin d → ℤ, x = (3 : ℝ) ^ (if l ≤ V.scale then l else V.scale - 2) •
        fun i ↦ (k i : ℝ)) ∧
    (∀ l ≤ c' + 1, ((twoCDFamily z c' m l).card : ℝ) ≤
      1 * (3 : ℝ) ^ ((d : ℝ) * max 0 ((m : ℝ) - l))) := by
  refine ⟨fun l _ x hx ↦ ?_, fun l _ ↦ ?_⟩
  · unfold twoCDFamily at hx
    split_ifs at hx with hl
    · obtain ⟨⟨k, _, rfl⟩, _⟩ := twoCD_mem_centres.1 hx
      refine ⟨by omega, (3 : ℤ) ^ (c' - 2 - l).toNat • j₀ + k, ?_⟩
      rw [ite_eq_left (show l ≤ V.scale by omega)]
      have h3 : (3 : ℝ) ^ (c' - 2) = (3 : ℝ) ^ l * (3 : ℝ) ^ (c' - 2 - l).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ three_ne_zero,
          add_sub_cancel]
      funext a
      rw [hz]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h3, Int.cast_add, Int.cast_mul,
        Int.cast_pow, Int.cast_ofNat]
      ring
    · exact (Finset.notMem_empty _ hx).elim
  · unfold twoCDFamily
    rw [one_mul]
    split_ifs with hl
    · have h1 := twoCD_card_centres_le z (show l ≤ m by omega)
      have h2 : (((m - l).toNat : ℕ) : ℝ) = (m : ℝ) - l := by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ m - l by omega)
      have h3 : (0 : ℝ) ≤ (m : ℝ) - l := h2 ▸ Nat.cast_nonneg _
      rw [max_eq_right h3, ← h2, ← Nat.cast_mul, Real.rpow_natCast]
      exact_mod_cast h1
    · rw [Finset.card_empty, Nat.cast_zero]
      exact Real.rpow_nonneg (by norm_num) _

private theorem twoCD_unpack [NeZero d] {M : ABKModel d} {CX δcnt ε₀ : ℝ} {h : ℕ}
    {T : Finset ℤ} {V : Window d} {cV : ℤ} {s₀ rs Ct p γ : ℝ} (hγ : M.gamma = γ) {D a : ℕ}
    {Y : (ℤ → ShellField d) → ℝ≥0∞} {B : ℝ≥0∞ → ℝ≥0∞}
    (H : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B) :
    AEMeasurable Y M.P.toMeasure ∧ ∃ (ι : Type) (_ : Countable ι)
      (E : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y),
      (∀ α, (E.index α).Admissible D a) ∧ (∀ α, ((E.power 15).index α).Admissible D a) ∧
        ∀ q, E.norm CX (radiusProfile Ct p γ rs) q ≤ B q := by
  subst hγ
  exact H

private theorem twoCD_pack [NeZero d] {M : ABKModel d} {CX δcnt ε₀ : ℝ} {h : ℕ}
    {T : Finset ℤ} {V : Window d} {cV : ℤ} {s₀ rs Ct p γ : ℝ} (hγ : M.gamma = γ) {D a : ℕ}
    {Y : (ℤ → ShellField d) → ℝ≥0∞} {B : ℝ≥0∞ → ℝ≥0∞} (hY : AEMeasurable Y M.P.toMeasure)
    {ι : Type} [Countable ι]
    (E : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y)
    (hE : ∀ α, (E.index α).Admissible D a) (hP : ∀ α, ((E.power 15).index α).Admissible D a)
    (hn : ∀ q, E.norm CX (radiusProfile Ct p γ rs) q ≤ B q) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B := by
  subst hγ
  exact ⟨hY, ι, inferInstance, E, hE, hP, hn⟩

private theorem twoCD_expansion_congr {Ω Atom ι : Type*} {m : MeasurableSpace Ω} [Countable ι]
    {μ : @Measure Ω m} {outside : MeasurableSpace Ω} {countExp : Ω → ℝ≥0∞}
    {error : Atom × ℕ → Ω → ℝ≥0∞} {Y Y' : Ω → ℝ≥0∞} (hY : Y = Y')
    (E : Expansion (m := m) ι μ outside countExp error Y) :
    ∃ E' : Expansion (m := m) ι μ outside countExp error Y', E'.index = E.index ∧
      ∀ CX prof q, E'.norm CX prof q = E.norm CX prof q := by
  subst hY
  exact ⟨E, rfl, fun _ _ _ ↦ rfl⟩

/-- The expansion of `Y⁰` at a root, given that of the box variable of part (b). -/
theorem exists_twoCD_root (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) (Nstar : ℕ)
    {s₀ cT Ct Q Estar : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32)) (hcT : cT ∈ Set.Ioc 0 1)
    (hCt : 1 ≤ Ct) (hQ : 1 ≤ Q) (hEs : (d : ℝ) * Nstar ≤ Estar) {N D : ℕ} (hN : 1 ≤ N)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4)
    (hD : 2 ^ 12 * (N + 1) ≤ D) {Cab tc Cc Ad : ℝ} (hCab : 0 < Cab) (htc : 0 < tc)
    (hCc : 0 < Cc) (hAd : 0 ≤ Ad) :
    ∃ C0 c₀ : ℝ, 0 ≤ C0 ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c₁ ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c₁ γ₀ → ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      1 ≤ (h : ℝ) ∧ (h : ℝ) * Real.sqrt (γ * (p + h)) ≤ 1 ∧ γ * ((Nstar : ℝ) * h) ≤ 1 ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (c' mΞ : ℤ) (zΞ : Vec d) (j₀ : Fin d → ℤ), c' < mΞ → mΞ - c' ≤ (Nstar : ℤ) * h →
      zΞ = (3 : ℝ) ^ (c' - 2) • (fun a ↦ (j₀ a : ℝ)) →
      ∀ (V : Window d), V.scale = c' → (V.rot : Mat d) = 1 →
      ∀ (cV : ℤ) (Tm : Finset ℤ), IsRoot h Nstar V cV Tm →
      ∀ (CX δcnt ε₀ : ℝ) (Yb : (ℤ → ShellField d) → ℝ≥0∞),
      IsAdmissibleAtRoot M CX δcnt ε₀ h Tm V cV s₀ (rStar cT cstar γ h) Ct p (4096 * N) 0 Yb
        (fun q ↦ if q ∈ Set.Icc 1 (ENNReal.ofReal (2 * Q * p))
          then ENNReal.ofReal (Cab * h * Real.sqrt (γ * (p + h))) else ⊤) →
      IsAdmissibleAtRoot M CX δcnt ε₀ h Tm V cV s₀ (rStar cT cstar γ h) Ct p D 0
        (fun ω ↦ ENNReal.ofReal Ad *
          (twoCDGradient M zΞ c' mΞ Yb (((Nstar : ℝ) * h + 1)⁻¹ * (Real.sqrt h)⁻¹) tc
              ((d : ℝ) * Nstar) h Cc ω *
            (1 + twoCDEllipticitySum M zΞ c' mΞ ω) ^ (1 / 2 : ℝ) + (1 + Yb ω)))
        (orderBound Q p C0) := by
  obtain ⟨Cb, cB, hCb, hcB, HB⟩ :=
    root_expansion_b d hd cstar κ hcstar hκ Nstar s₀ hs₀ cT hcT Ct hCt
  obtain ⟨Ae, ce, hAe, hce, HE⟩ :=
    exists_two_window_error_expansion d hd hcstar hκ Nstar hs₀ hcT hCt
  obtain ⟨Ag, cg, hAg, hcg, HG⟩ :=
    exists_two_window_grid_error_expansion d hd hcstar hκ Nstar hs₀ hcT hCt
  let R := max (4 * ((N : ℝ) + 1) * Q) (1 + 2 * (d : ℝ) * ((Nstar : ℝ) + 2))
  have hR1 : 1 ≤ R := le_trans (le_add_of_nonneg_right (by positivity)) (le_max_right _ _)
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  let G := Ag * Real.sqrt R
  have hG : 0 < G := mul_pos hAg (Real.sqrt_pos.2 hR0)
  let B := 3 + G
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [hG]
  let CY := Cb 1
  have hCY : 1 ≤ CY := hCb 1 le_rfl
  let C0 := Ad * (Cc * (3 + Cab) * CY + (1 + Cab))
  have hC0 : 0 ≤ C0 := by
    have : 0 ≤ CY := by linarith only [hCY]
    dsimp only [C0]
    positivity
  let c₀ := min cB (min ce cg)
  have hc₀ : c₀ ∈ Set.Ioc 0 1 :=
    ⟨lt_min hcB.1 (lt_min hce.1 hcg.1), (min_le_left _ _).trans hcB.2⟩
  let Ar := Ae * Real.sqrt (4 * Q) + 1
  have hAr : 0 < Ar := by
    have : 0 ≤ Ae := zero_le_one.trans hAe
    dsimp only [Ar]
    positivity
  obtain ⟨δ, hδ, _, HR⟩ := exists_two_window_moment_room hκ.1 hAr hR0 hc₀.1
    (H := max 2 (((Nstar : ℝ) + 1) / tc))
  obtain ⟨γx, hγx, _, HX⟩ := exists_two_window_energy_expansion hκ.1 hNs hN4 hN
    (show 3 ≤ B by dsimp only [B]; linarith only [hG])
  refine ⟨C0, c₀, hC0, hc₀, fun c₁ hc₁ ↦ ?_⟩
  obtain ⟨γB, hγB, HB⟩ := HB c₁ ⟨hc₁.1, hc₁.2.trans (min_le_left _ _)⟩
  obtain ⟨γe, hγe, HE⟩ := HE c₁ ⟨hc₁.1, hc₁.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨γg, hγg, HG⟩ := HG c₁ ⟨hc₁.1, hc₁.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨min γB (min γe (min γg (min δ γx))),
    lt_min hγB.1 (lt_min hγe.1 (lt_min hγg.1 (lt_min hδ hγx))), fun γ p hr h hh ↦ ?_⟩
  obtain ⟨hB', h'⟩ := le_min_iff.1 (show γ ≤ min γB (min γe (min γg (min δ γx))) from hr.2.1)
  obtain ⟨he', h'⟩ := le_min_iff.1 h'
  obtain ⟨hg', h'⟩ := le_min_iff.1 h'
  obtain ⟨hδ', hx'⟩ := le_min_iff.1 h'
  have hrg {g : ℝ} (hg : γ ≤ g) : (γ, p) ∈ admissibleRange κ c₁ g := ⟨hr.1, hg, hr.2.2⟩
  have hhdef : (blockLength κ γ).toNat = h := by rw [← hh, Int.toNat_natCast]
  have hγ : 0 < γ := hr.1
  have hp : 2 ≤ p := hr.2.2.1
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hQp : 0 ≤ Q * p := mul_nonneg (zero_le_one.trans hQ) hp0
  obtain ⟨hh1, hhLarge, haSmall, hRoom⟩ := HR (hrg hδ') (hc₁.2.trans hc₀.2)
  rw [hhdef] at hh1 hhLarge hRoom
  have hh2 : (2 : ℝ) ≤ h := (le_max_left _ _).trans hhLarge
  have hgam : γ * (h : ℝ) ^ 2 * (p + h) ≤ 1 / R := by
    have h1 := (le_div_iff₀ (show 0 < γ * (h : ℝ) ^ 2 by positivity)).1 hRoom
    rw [le_div_iff₀ hR0]
    exact (le_of_eq (by ring)).trans (h1.trans hc₀.2)
  have hgam1 : γ * (h : ℝ) ^ 2 * (p + h) ≤ 1 :=
    hgam.trans ((div_le_one hR0).2 hR1)
  have hsqrtbox : (h : ℝ) * Real.sqrt (γ * (p + h)) ≤ 1 := by
    have h1 : (h : ℝ) * Real.sqrt (γ * (p + h)) = Real.sqrt (γ * (h : ℝ) ^ 2 * (p + h)) := by
      rw [show γ * (h : ℝ) ^ 2 * (p + h) = (h : ℝ) ^ 2 * (γ * (p + h)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
    rw [h1]
    exact Real.sqrt_le_one.2 hgam1
  have hNR : γ * ((Nstar : ℝ) * h) ≤ 1 := by
    have h2 : γ * (h : ℝ) ≤ γ * (h : ℝ) ^ 2 * (p + h) := by
      have h3 : (h : ℝ) ≤ (h : ℝ) ^ 2 * (p + h) := by
        have h4 : (h : ℝ) ≤ (h : ℝ) ^ 2 := le_self_pow₀ hh1 two_ne_zero
        exact h4.trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith only [hp, hh1]))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 hγ.le
    have h5 : (Nstar : ℝ) ≤ R := by
      refine le_trans ?_ (le_max_right _ _)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have := mul_le_mul_of_nonneg_right hd1 (show (0 : ℝ) ≤ (Nstar : ℝ) + 2 by positivity)
      linarith only [this, (Nat.cast_nonneg Nstar : (0 : ℝ) ≤ Nstar)]
    calc
      γ * ((Nstar : ℝ) * h) = (Nstar : ℝ) * (γ * h) := by ring
      _ ≤ R * (1 / R) := mul_le_mul h5 (h2.trans hgam) (by positivity) hR0.le
      _ = 1 := mul_one_div_cancel hR0.ne'
  refine ⟨hh1, hsqrtbox, hNR, ?_⟩
  intro M hM hrot c' mΞ zΞ j₀ hcm hspan hz' V hV hVrot cV Tm hroot CX δcnt ε₀ Yb hbox
  have HEM := HE (hrg he') M hM hrot
  have HGM := HG (hrg hg') M hM hrot
  have HBM := HB γ p (hrg hB') M hM hrot
  let rs := rStar cT cstar γ h
  dsimp only at HEM HGM HBM
  rw [hhdef] at HEM HGM HBM
  classical
  let β := ((Nstar : ℝ) * h + 1)⁻¹ * (Real.sqrt h)⁻¹
  obtain ⟨_, βpos, _, hτ⟩ := two_window_threshold_weights (Nstar := Nstar) hh1 htc
    ((le_max_right _ _).trans hhLarge)
  let Ecap := (d : ℝ) * Nstar
  obtain ⟨hYbm, ιb, hιb, Eb, hbi, hbp, hbn⟩ := twoCD_unpack (γ := γ) hM.1 hbox
  let : Countable ιb := hιb
  let rad := radiusProfile Ct p γ rs
  let Db := 256 * N
  have hbd (j) : (Eb.index j).Admissible Db 0 := by
    have h1 := twoCD_length_le_of_power Eb hbp j
    exact ⟨by dsimp only [Db]; omega, (hbi j).2⟩
  have hVc : V.scale ≤ mΞ := by omega
  have hlat : ∃ j : Fin d → ℤ, zΞ = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (j a : ℝ) :=
    ⟨j₀, by rw [hV]; exact hz'⟩
  have hcut {a : ℝ} (ha : c₀ ≤ a) : c₀ / (γ * (h : ℝ) ^ 2) ≤ a / (γ * (h : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right ha (by positivity)
  have hPR : 4 * ((N : ℝ) + 1) * Q ≤ R := le_max_left _ _
  have horder (q : ℝ) (hq : q ≤ 4 * ((N : ℝ) + 1) * Q * p) :=
    twoCD_orders (d := d) (Nstar := Nstar) (q := q) hp0 hh1 hPR (le_max_right _ _) hRoom
      hcm.le hspan hq
  have h4P (q : ℝ) (hq : q ≤ 4 * Q * p) : q ≤ 4 * ((N : ℝ) + 1) * Q * p := by
    refine hq.trans ?_
    have : 4 * Q * p * 1 ≤ 4 * Q * p * ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
    linarith only [this]
  -- the error of `Ξ`
  have hspanE : mΞ ≤ V.scale + (Nstar : ℤ) * h + 10 := by omega
  obtain ⟨ιE, hιE, EE, hEd, hEn⟩ := HEM V hVrot cV Tm hroot zΞ mΞ mΞ hlat
    hVc hspanE le_rfl (1 / 16) ⟨hs₀.2.trans (by norm_num), by norm_num⟩ CX δcnt ε₀
  let : Countable ιE := hιE
  have hEsmall (q : ℝ) (hq1 : 1 ≤ q) (hq : q ≤ 4 * Q * p) :
      EE.norm CX rad (ENNReal.ofReal q) ≤ 1 := by
    refine (hEn q ⟨hq1, (horder q (h4P q hq)).1.trans (hcut
      ((min_le_right _ _).trans (min_le_left _ _)))⟩).trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmax : max p q ≤ 4 * Q * p :=
      max_le (le_mul_of_one_le_left hp0 (by linarith only [hQ])) hq
    have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmax hγ.le)
    rw [mul_assoc, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * Q)] at hs
    refine (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hAe)).trans ?_
    refine le_trans ?_ haSmall
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)
  -- the maxima of the errors over the grid
  have hspanG : mΞ ≤ V.scale + (Nstar : ℤ) * h := by omega
  have Hk (k : ℤ) (hk : k ∈ Finset.Icc c' mΞ) :
      ∃ F : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h Tm V cV
        s₀ rs (Fin 4) (twoCDGridMax M zΞ c' mΞ k), (∀ j, (F.index j).Admissible 3 0) ∧
      ∀ q : ℝ, 1 ≤ q → q ≤ 4 * ((N : ℝ) + 1) * Q * p →
        F.norm CX rad (ENNReal.ofReal q) ≤ ENNReal.ofReal (G * Real.sqrt ((p + h) * γ)) := by
    have hk' := Finset.mem_Icc.1 hk
    have hVk : V.scale ≤ k := by omega
    obtain ⟨F, hF, hFn⟩ := HGM V hVrot cV Tm hroot zΞ k mΞ hVk hk'.2 hspanG hlat (1 / 32)
      ⟨hs₀.2, by norm_num⟩ CX δcnt ε₀
    have hYeq : (fun ω ↦ ⨆ j : cellIndex d (V.scale - 2) mΞ, ENNReal.ofReal (cubeError M (1 / 32)
        (zΞ + (3 : ℝ) ^ (V.scale - 2) • (fun a ↦ (j.1 a : ℝ))) k mΞ ω)) =
        twoCDGridMax M zΞ c' mΞ k := by
      rw [hV]
      rfl
    obtain ⟨F', hF'i, hF'n⟩ := twoCD_expansion_congr hYeq F
    refine ⟨F', fun j ↦ hF'i ▸ hF j, fun q hq1 hq ↦ ?_⟩
    refine (hF'n _ _ _).le.trans ?_
    have ho := (horder q hq).2
    rw [← hV] at ho
    refine (hFn q hq1 (ho.1.trans (hcut ((min_le_right _ _).trans
      (min_le_right _ _))))).trans (ENNReal.ofReal_le_ofReal ?_)
    have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ho.2 hγ.le)
    rw [mul_assoc R, Real.sqrt_mul hR0.le] at hs
    exact (mul_le_mul_of_nonneg_left hs hAg.le).trans_eq (by dsimp only [G]; ring)
  -- the inverse ellipticities
  obtain ⟨hfam, hcard⟩ := twoCD_family_hypotheses V hV hcm j₀ hz'
  have hl₂ : c' + 1 ≤ V.scale + (Nstar : ℤ) * h + 9 := by omega
  have hl₃ : mΞ ≤ c' + 1 + (Nstar : ℤ) * h := by omega
  have hnear : ∀ l, V.scale < l → l ≤ c' + 1 → (((twoCDFamily zΞ c' mΞ l).filter fun x ↦
      V.IsNear (rotCube (V.rot : Mat d) x (l + 1))).card : ℝ) ≤ 1 := by
    intro l hl _
    have hl' : ¬l ≤ c' - 2 := by omega
    simp only [twoCDFamily, ite_eq_right hl', Finset.filter_empty, Finset.card_empty,
      Nat.cast_zero, zero_le_one]
  obtain ⟨EW, hWd, hWn⟩ := HBM V cV Tm hroot mΞ hVc 1 le_rfl
    (c' + 1) (c' + 1) mΞ le_rfl (by omega) hl₂ (by omega) hl₃
    (twoCDFamily zΞ c' mΞ) hfam hcard hnear
    (fun l ↦ (3 : ℝ) ^ (-((c' + 1 - l : ℤ) : ℝ))) (fun _ _ ↦ Real.rpow_nonneg (by norm_num) _)
    (fun _ _ ↦ le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) _) (by norm_num))
    (fun l h1 h2 ↦ (lt_irrefl _ (h1.trans_le h2)).elim) CX δcnt ε₀ 3 0 le_rfl
  have hWeq : (fun ω ↦ (1 + ∑' l : Set.Iic (c' + 1),
      ENNReal.ofReal ((3 : ℝ) ^ (-((c' + 1 - l : ℤ) : ℝ))) *
        ⨆ x : twoCDFamily zΞ c' mΞ l,
          rootInverseEllipticity M (V.rot : Mat d) x l (l + 1) mΞ ω) ^ (1 / 2 : ℝ)) =
      fun ω ↦ (1 + twoCDEllipticitySum M zΞ c' mΞ ω) ^ (1 / 2 : ℝ) := by
    rw [hVrot]
    rfl
  obtain ⟨EW', hW'i, hW'n⟩ := twoCD_expansion_congr hWeq EW
  have hWnorm (q : ℝ) (hq1 : 1 ≤ q) (hq : q ≤ 4 * Q * p) :
      EW'.norm CX rad (ENNReal.ofReal q) ≤ ENNReal.ofReal CY := by
    refine (hW'n _ _ _).le.trans ?_
    exact hWn q ⟨hq1, (horder q (h4P q hq)).1.trans
      (hcut (min_le_left _ _))⟩
  have hCabY : Cab * h * Real.sqrt (γ * (p + h)) ≤ Cab := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right hCab.le hsqrtbox
  have hbnorm (q : ℝ) (hq1 : 1 ≤ q) (hq : q ≤ 2 * Q * p) :
      Eb.norm CX rad (ENNReal.ofReal q) ≤ ENNReal.ofReal Cab := by
    have hmem : ENNReal.ofReal q ∈ Set.Icc 1 (ENNReal.ofReal (2 * Q * p)) :=
      ⟨ENNReal.one_le_ofReal.2 hq1, ENNReal.ofReal_le_ofReal hq⟩
    have h := hbn (ENNReal.ofReal q)
    rw [ite_eq_left hmem] at h
    exact h.trans (ENNReal.ofReal_le_ofReal hCabY)
  have hsum : ((Finset.Icc c' mΞ).card : ℝ) * β * (G * Real.sqrt ((p + h) * γ)) ≤
      B * Real.sqrt (p * γ) :=
    twoCD_sum_small hh2 hp hγ.le (Nat.cast_nonneg _) (by
      have H := Int.card_Icc_of_le c' mΞ (by omega)
      have h1 : ((Finset.Icc c' mΞ).card : ℤ) ≤ (Nstar : ℤ) * h + 1 := by
        rw [H]
        omega
      exact_mod_cast h1) hG.le (by dsimp only [B]; linarith only)
  have hEcap : Ecap ≤ Estar := hEs
  have hτB : (h : ℝ) ^ (-B) ≤ tc * β :=
    (Real.rpow_le_rpow_of_exponent_le hh1
      (neg_le_neg (by dsimp only [B]; linarith only [hG]))).trans hτ
  obtain ⟨ι, hι, F0, hF0d, hF0n⟩ := HX c₁ γ p (hc₁.2.trans hc₀.2) (hrg hx') h hh
    (outsideSigma_le_completedSigma M V) CX rad Eb EE EW' (D := Db)
    (by dsimp only [Db]; omega) hbd (fun j ↦ (hEd j).1) (fun j ↦ hW'i ▸ (hWd j).1)
    (twoCDGridMax M zΞ c' mΞ) (Finset.Icc c' mΞ) Q (G * Real.sqrt ((p + h) * γ)) β tc Ecap
    Cab CY Cc Ad hQ βpos.le hCc.le hAd hCab.le (zero_le_one.trans hCY)
    hsum (by dsimp only [Ecap]; positivity) hEcap (mul_pos htc βpos) hτB Hk hbnorm hEsmall
    hWnorm
  let : Countable ι := hι
  have hY0m : AEMeasurable (fun ω ↦ ENNReal.ofReal Ad *
      (twoCDGradient M zΞ c' mΞ Yb β tc Ecap h Cc ω *
        (1 + twoCDEllipticitySum M zΞ c' mΞ ω) ^ (1 / 2 : ℝ) + (1 + Yb ω))) M.P.toMeasure := by
    have hW := ((measurable_const (a := (1 : ℝ≥0∞))).add
      (twoCD_measurable_ellipticitySum M zΞ c' mΞ)).pow_const (1 / 2 : ℝ)
    exact (((twoCD_measurable_gradient M zΞ c' mΞ hYbm β tc Ecap h Cc).mul hW.aemeasurable).add
      (aemeasurable_const.add hYbm)).const_mul _
  have hD' : 16 * (Db + 3) ≤ D := by dsimp only [Db]; omega
  refine twoCD_pack (γ := γ) hM.1 hY0m F0 
    (fun j ↦ ⟨(hF0d j).1.trans (show Db + 3 ≤ D by omega), (hF0d j).2⟩)
    (fun j ↦ ?_) fun q ↦ ?_
  · have H := F0.admissible_power hF0d 15 j
    exact ⟨H.1.trans hD', H.2⟩
  unfold orderBound
  split_ifs with hq
  swap
  · exact le_top
  have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq.2
  obtain ⟨r, hr1, hrQ, rfl⟩ : ∃ r : ℝ, 1 ≤ r ∧ r ≤ Q * p ∧ q = ENNReal.ofReal r := by
    refine ⟨q.toReal, ?_, ?_, (ENNReal.ofReal_toReal hqt).symm⟩
    · simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hqt hq.1
    · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq.2).trans_eq (ENNReal.toReal_ofReal hQp)
  exact hF0n r hr1 hrQ

end AnomalousScaling.TwoLevel
