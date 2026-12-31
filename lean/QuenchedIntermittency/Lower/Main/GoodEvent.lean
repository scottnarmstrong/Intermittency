module

public import QuenchedIntermittency.Lower.Main.DiscardedEnergy
public import QuenchedIntermittency.Lower.Cells.Good
public import QuenchedIntermittency.Lower.Bad.Path
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Prelim.RegAB.Triple
import QuenchedIntermittency.Lower.Bad.Assembly
import QuenchedIntermittency.Lower.Main.Constants
import QuenchedIntermittency.Lower.Main.Event
import QuenchedIntermittency.Lower.Main.Interior
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Defs.Box

/-! # The slope-independent good event

The constants of the concrete cell test, the scale spacing, and the
small-disorder threshold give the event in `05-lower.tex:18,35–36`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim
open scoped ENNReal

namespace QuenchedIntermittency

/-- Turn the bad-volume tail into the slope-independent event of Step 4.
On the same event, the discarded energy obeys the budget in (3.2) and the
small-cube energy is available for every eligible centre and depth. -/
theorem qilowC_event_with_energy_budget (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ Cα C₁ K Γ : ℝ, 1 ≤ Cα ∧ 1 ≤ C₁ ∧ 0 < K ∧ 0 < Γ ∧
    ∀ γ ≤ Γ, ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m m' : ℤ) (y : Fin d → ℤ),
    let U := cube (latticePt m' y) m'
    U ⊆ cube 0 (m - 2) → m' ≤ m →
    ∀ (Δ : ℕ), 4 ≤ Δ → ∀ k : ℤ, 25 * (Δ : ℤ) ≤ k →
    2 * Cα * Real.sqrt γ ≤ 1 / (12 * (Δ : ℝ)) →
    ∀ good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d),
    let L := m' - k
    let T := lowT Δ k
    let Ω₀ := lowInteriorRegion U (m' - lowS k)
    let V := lowBadRegion L Ω₀ (lowBadCellEvent L Δ T good)
    M.P.toMeasure {ω | (1 / 3) ^ T * volume U < volume (V ω)} ≤ 3 * (1 / 3) ^ T →
    ∃ G : Set (ℤ → ShellField d),
      M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(lowC0 Δ * k))) ∧
      ∀ ω ∈ G, ∀ ξ : Vec d, vecNorm ξ = 1 →
        let grad := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
        let f (x : Vec d) := M.nu * vecNormSq (grad x)
        IntegrableOn f (U \ Ω₀) ∧ IntegrableOn f (V ω) ∧
        (∫ x in U \ Ω₀, f x) + (∫ x in V ω, f x) ≤
          C₁ * ((k : ℝ) + 3) ^ 12 * (sigmaBar M m * volume.real U) *
            (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
            ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
              (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ∧
        (∀ x ∈ U, ∀ r : ℤ, lowS k ≤ m - r → IntegrableOn f (cube x r) ∧
          (∫ z in cube x r, f z) ≤ K * ((k : ℝ) + 3) ^ 12 * sigmaBar M m *
            (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - r : ℤ) : ℝ)) * volume.real (cube x r)) := by
  obtain ⟨Creg, Cα, γSS, hreg, hCα, hss, Hreg⟩ := qilowC_discarded_energy_and_small_cubes d hcstar
  obtain ⟨C₄, γ₄, h₄, hγ₄, H₄⟩ := qilowC_full_cube_tail d hcstar
  let Ctail := C₄ + Creg * Real.exp (2 * Creg) + 3
  let Cenergy := 8 * (d : ℝ) * Creg ^ 2 * C₄ ^ 2
  have hCtail : 1 ≤ Ctail := by
    dsimp only [Ctail]
    linarith only [h₄, show 0 ≤ Creg * Real.exp (2 * Creg) by positivity]
  refine ⟨Cα, max Ctail Cenergy, 4 * Creg ^ 2 * C₄ ^ 2, min γSS γ₄, hCα,
    hCtail.trans (le_max_left ..), by positivity, lt_min hss hγ₄, ?_⟩
  intro γ hγ M hM hR m m' y U hU hml Δ hΔ k hk hdis good L T Ω₀ V hvol
  let μ := M.P.toMeasure
  obtain ⟨X, _, hXt, hregAE⟩ := Hreg γ (hγ.trans (min_le_left ..)) M hM m
  have event_of_ae {P : (ℤ → ShellField d) → Prop} (hP : ∀ᵐ ω ∂μ, P ω) :
      ∃ A : Set (ℤ → ShellField d), μ Aᶜ = 0 ∧ ∀ ω ∈ A, P ω :=
    ⟨{ω | P ω}, ae_iff.1 hP, fun _ hw ↦ hw⟩
  obtain ⟨A, hA, hAreg⟩ := event_of_ae hregAE
  let E := {ω | 1 + homogErrorS (1 / 32) 1 (0 : Vec d) m (coeffField M.nu m ω) (sigmaBar M m) ≤
    C₄ * ((k : ℝ) + 3) ^ 6}
  let G := ((E ∩ {ω | (X ω : ℤ) ≤ lowS k}) ∩ {ω | volume (V ω) ≤ (1 / 3) ^ T * volume U}) ∩ A
  have hE : μ Eᶜ ≤ ENNReal.ofReal (C₄ * Real.exp (-(k : ℝ))) := by
    simpa only [E, Set.compl_ofPred, not_le] using
      H₄ γ M hM hR (hγ.trans (min_le_right ..)) m k (by omega)
  have hG := qilowC_event_of_cell_tests M m k L good Δ hΔ hk
    (by linarith only [h₄]) (zero_le_one.trans hreg) A X hA hXt hE hvol
  refine ⟨G, hG.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_nonneg _))), ?_⟩
  intro ω hω ξ hξ grad f
  obtain ⟨hstrip, hbad, henergy, hsmall⟩ :=
    hAreg ω hω.2 m' k y Δ hΔ hk hω.1.1.2 hdis hU hml C₄ (by linarith only [h₄]) hω.1.1.1
      (lowBadCellEvent L Δ T good) hω.1.2 ξ hξ
  refine ⟨hstrip, hbad, henergy.trans ?_, hsmall⟩
  have hσ := (Annealed.sigmaBar M m).2
  have hv : 0 ≤ volume.real U := ENNReal.toReal_nonneg
  gcongr
  exact le_max_right Ctail Cenergy

/-- Choose the constants of the concrete good-cell test and obtain the
slope-independent event with the prescribed bound on discarded energy.
The top tolerance and the comparison depth can be chosen after the
bottom-test constants are known. -/
theorem qilowC_good_event (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ ε₀ δcnt CX Cα C₆ cw cflat Cδ K2 : ℝ,
      ε₀ ∈ Set.Ioc 0 (1 / 4) ∧ δcnt ∈ Set.Ioc 0 1 ∧ 1 ≤ CX ∧
      IsRegularityTriple d cstar ε₀ δcnt CX ∧
      1 ≤ Cα ∧ 10 ≤ C₆ ∧ 0 < cw ∧ cw ≤ 1 ∧ 0 < cflat ∧ cflat ≤ 1 ∧ 1 ≤ Cδ ∧ 1 ≤ K2 ∧
    ∀ (b : ℕ) (ε₂ : ℝ), ε₂ ∈ Set.Ioc 0 (1 / 2) →
    ∃ (Δ k₀ : ℕ) (C₁ : ℝ), 4 ≤ Δ ∧ 25 * Δ ≤ k₀ ∧ 2 * b + 20 ≤ k₀ ∧ 1 ≤ C₁ ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ Γ > (0 : ℝ),
    ∀ γ : ℝ, 0 < γ → γ ≤ Γ → let h := blockLength κ γ
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p →
      p ≤ cflat * (γ * (h : ℝ)) ^ (-(1 / 2 : ℝ)) →
    let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (h : ℝ) →
    ∀ (m m' : ℤ) (y : Fin d → ℤ),
    let U := cube (latticePt m' y) m'
    U ⊆ cube 0 (m - 2) → ∀ k : ℤ, (k₀ : ℤ) ≤ k → k ≤ m' - n - kin →
    let L := m' - k
    let s := m' - lowS k
    let T := lowT Δ k
    let Ω₀ := lowInteriorRegion U s
    let good (l : ℤ) (z : Fin d → ℤ) :=
      {ω | ∃ hnl : n ≤ l, LowGoodCell M ω e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b m l hnl z}
    ∃ G : Set (ℤ → ShellField d),
      M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(lowC0 Δ * k))) ∧
      ∀ ω ∈ G, ∀ ξ : Vec d, vecNorm ξ = 1 →
        let grad := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
        let f (x : Vec d) := M.nu * vecNormSq (grad x)
        let V := lowBadRegion L Ω₀ (lowBadCellEvent L Δ T good) ω
        IntegrableOn f (U \ Ω₀) ∧ IntegrableOn f V ∧
        (∫ x in U \ Ω₀, f x) + (∫ x in V, f x) ≤
          C₁ * ((k : ℝ) + 3) ^ 12 * (sigmaBar M m * volume.real U) *
            (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
            ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
              (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) := by
  obtain ⟨ε₀, δcnt, CX, hε₀, hδ, hCX, hTriple⟩ := exists_isRegularityTriple d hd hcstar.1
  obtain ⟨Cα, C₁, K, γSS, hCα, hC₁, _, hss, Hreg⟩ := qilowC_event_with_energy_budget d hcstar.1
  obtain ⟨C₆, cw, cflat, Cδ, K2, C₃, D, Ccnt, J, h₆, hcw, hcw₁, hf, hf₁, hCδ, hK2,
    h₃, hD, hcnt, Hcells⟩ := qilowB_bad_cell d hd hcstar hκ ⟨hε₀.1, hε₀.2.trans (by norm_num)⟩
  refine ⟨ε₀, δcnt, CX, Cα, C₆, cw, cflat, Cδ, K2, hε₀, hδ, hCX, hTriple,
    hCα, h₆, hcw, hcw₁, hf, hf₁, hCδ, hK2, ?_⟩
  intro b ε₂ hε₂
  obtain ⟨Ct, hCt, Hcells⟩ := Hcells ε₂ hε₂
  obtain ⟨jd, hjd⟩ := pow_unbounded_of_one_lt (2 * (1 + Real.sqrt (d : ℝ))) (by norm_num : (1 : ℝ) < 3)
  have hj : 1 + Real.sqrt (d : ℝ) ≤ (3 : ℝ) ^ (jd : ℤ) / 2 := by rw [zpow_natCast]; linarith
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let C := Real.sqrt (d : ℝ) * K2 * (D * C₃ ^ 4)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨Δ, hΔb, hΔj, _, hreplace⟩ := qilowC_choose_spacing
    (Creg := 0) le_rfl hC (show 0 < cw / 4 by positivity) (max b (jd + J)) jd
  have hJ : jd + 2 + J ≤ Δ := le_trans (by omega) hΔb
  have hb : b + 10 ≤ Δ := le_trans (by omega) hΔb
  have hΔ : 4 ≤ Δ := by omega
  have hreplace' : Real.sqrt (d : ℝ) * K2 * (D * C₃ ^ 4 *
    (3 : ℝ) ^ (-(7 / 8 : ℝ) * ((Δ - jd - 2 : ℕ) : ℝ))) ≤ cw / 4 := by
    simpa only [C, mul_assoc] using hreplace
  let k₀ := max (25 * Δ) (2 * b + 20)
  refine ⟨Δ, k₀, C₁, hΔ, le_max_left .., le_max_right .., hC₁, ?_⟩
  intro Cmol hmol
  obtain ⟨Γb, hΓb, Hcells⟩ := Hcells Cmol hmol
  let Θ := min Γb γSS
  obtain ⟨Γ, hΓ, hΘ, Hγ⟩ := qilowC_choose_disorder (Γ := Θ)
    hκ.1 hf (lt_min hΓb hss) (zero_lt_one.trans_le hCα)
    (zero_lt_one.trans_le hCt) (zero_lt_one.trans_le hcnt) hδ.1 (zero_lt_one.trans_le hCX)
    (show 0 < (243 : ℝ) ^ d * Ccnt * (3 : ℝ) ^ d by positivity)
    (q₁ := 1) (q₂ := 1) (H := 5) one_pos one_pos (show 0 < Δ by omega)
  refine ⟨Γ, hΓ, ?_⟩
  intro γ hγ hsmall h M hM hR e' he p hp hpmax kin n hν m m' y U hU k hk hkmax L s T Ω₀ good
  have hΘ' := hsmall.trans hΘ
  obtain ⟨_, hh, _, hα, htop, hδγ, hsmallcnt, _, _⟩ := Hγ γ hγ hsmall
  have hα' : 2 * Cα * Real.sqrt γ ≤ 1 / (12 * (Δ : ℝ)) := by
    apply (le_div_iff₀ (show 0 < 12 * (Δ : ℝ) by positivity)).2
    linarith only [hα]
  have hkΔ : 25 * (Δ : ℤ) ≤ k := by
    exact (show 25 * (Δ : ℤ) ≤ k₀ by exact_mod_cast (le_max_left (25 * Δ) (2 * b + 20))).trans hk
  have hkb : 2 * (b : ℤ) + 20 ≤ k := by
    exact (show 2 * (b : ℤ) + 20 ≤ k₀ by exact_mod_cast (le_max_right (25 * Δ) (2 * b + 20))).trans hk
  have hml : m' ≤ m := by
    have H := ENNReal.toReal_mono (volume_cube_lt_top (0 : Vec d) (m - 2)).ne (measure_mono hU)
    change (volume U).toReal ≤ _ at H
    dsimp only [U] at H
    rw [TwoLevel.chain_volume_cube, TwoLevel.chain_volume_cube] at H
    by_contra! h
    exact (not_lt_of_ge H) (pow_lt_pow_left₀
      (zpow_lt_zpow_right₀ (by norm_num) (show m - 2 < m' by omega))
      (zpow_nonneg three_pos.le _) (NeZero.ne d))
  have hs0 : 0 ≤ lowS k := Int.ediv_nonneg (by omega) (by norm_num)
  have hLs : L ≤ s := by dsimp [L, s, lowS]; omega
  have hsm : s ≤ m' := by dsimp [s]; omega
  obtain ⟨hfin, hbase⟩ := qilowC_interior_base_cells hLs hsm y
  have hm : lowScale L 0 Δ T + 2 ≤ m := by
    have H := lowScale_top_le (show 0 < Δ by omega) (m' := m') hkb
    have hscale : lowScale L 0 Δ T = lowScale m' k Δ T := by simp [lowScale, L]
    rw [← hscale, ← show s = m' - lowS k from rfl] at H
    omega
  obtain ⟨_, hvolume⟩ := Hcells γ M hM hR hM.2.2 hγ (hΘ'.trans (min_le_left ..))
    p hp hpmax n hν e' he δcnt CX ⟨hδγ, hδ.2⟩ (zero_lt_one.trans_le hCX) hsmallcnt
    b Δ jd T hb hΔj hJ hj htop hreplace' (by exact_mod_cast hh) L m (by change n + kin ≤ L + Δ; dsimp [L]; omega) hm
  have hbad := hvolume hfin hbase (volume_cube_pos (latticePt m' y) m').ne'
    (volume_cube_lt_top (latticePt m' y) m').ne
  obtain ⟨G, hG, HG⟩ := Hreg γ (hΘ'.trans (min_le_right ..)) M hM hR m m' y hU hml
    Δ hΔ k hkΔ hα' good hbad
  refine ⟨G, hG, fun ω hω ξ hξ ↦ ?_⟩
  obtain ⟨hstrip, hbadI, henergy, _⟩ := HG ω hω ξ hξ
  exact ⟨hstrip, hbadI, henergy⟩

end QuenchedIntermittency
