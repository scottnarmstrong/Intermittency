module

public import QuenchedIntermittency.Ext.Good.ChargedCube
public import QuenchedIntermittency.Lower.Cells.Good
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
import QuenchedIntermittency.Lower.Bad.Assembly
import QuenchedIntermittency.Lower.Main.CellNumbers
import QuenchedIntermittency.Lower.Main.Constants
import QuenchedIntermittency.Lower.Main.GoodEvent
import QuenchedIntermittency.Lower.Main.Interior
import QuenchedIntermittency.Lower.Main.SigmaRatio
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.HomogModel.Diffusivity
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Zero.Cells.Seq

/-! # The finite-top lower bound below order two

*The multifractal structure*, `06-pressure.tex:149–161`. The two normalized bottom tests and the
normalized scale comparison are explicit inputs from the window estimates.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- Conditional finite-top lower bound in the interior at orders (1≤p<2).
The three window inputs are the (B1) and (B2) failure bounds, and the
normalized scale comparison between (l+2) and (m).
The exceptional event is chosen before the charge threshold and the slope. -/
theorem qgood_lower_bound_interior_of_subquadratic_window_tests_of_one_le
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    {C₆ cw Cδ K2 Cexp Cs : ℝ} (_hC₆ : 10 ≤ C₆) (hcw : cw ∈ Set.Ioc 0 1)
    (hCδ : 1 ≤ Cδ) (hK2 : 1 ≤ K2) (hCexp : 1 ≤ Cexp) (hCs : 0 < Cs) :
    ∃ (c₀ Cα C₁ C : ℝ) (k₀ Δ : ℕ), 0 < c₀ ∧ c₀ ≤ 1 ∧ 1 ≤ Cα ∧ 1 ≤ C₁ ∧ 1 ≤ C ∧
      1 ≤ k₀ ∧ 1 ≤ Δ ∧
    ∀ Cmol ≥ (0 : ℝ), ∃ c γstar : ℝ, 0 < c ∧ 0 < γstar ∧
    ∀ γ ∈ Set.Ioc (0 : ℝ) γstar,
      let h := blockLength κ γ
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 1 ≤ p → p < 2 →
      let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (h : ℝ) →
      (∀ l : ℤ, n + kin ≤ l → ∀ hnl : n ≤ l, ∀ zQ uJ,
        M.P.toMeasure {ω | ¬ LowBottomOne M ω e' p n cw l hnl zQ uJ} ≤ 1 / 500) →
      (∀ l : ℤ, ∀ hnl : n + 5 ≤ l, ∀ zQ uJ,
        M.P.toMeasure {ω | ¬ LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ} ≤ 1 / 1000) →
      ∀ (m : ℤ) (hmn : n + 2 ≤ m),
      (∀ l : ℤ, n + kin ≤ l → ∀ hnl : n + 2 ≤ l + 2, l + 2 ≤ m →
        ENNReal.ofReal (Cs * (3 : ℝ) ^
          (-(γ * growthExponent d p * (1 + Cexp / (h : ℝ)) * ((m - l : ℤ) : ℝ)))) *
          structureFn M e' p m n hmn ≤ structureFn M e' p (l + 2) n hnl) →
      ∀ (m' : ℤ) (y : Fin d → ℤ),
      let U := cube (latticePt m' y) m'
      U ⊆ cube (0 : Vec d) (m - 2) →
      ∀ k : ℤ, (k₀ : ℤ) ≤ k → k ≤ m' - n - kin →
      ∃ G : Set (ℤ → ShellField d),
        M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * (k : ℝ)))) ∧
        ∀ η > (0 : ℝ),
          C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
            ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
              (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
          ∀ ω ∈ G, ∀ ξ : Vec d, vecNorm ξ = 1 →
          η ≤ vecDot ξ (matVecMul (energyTensor M m U ω) ξ) →
          ENNReal.ofReal (c * η * (((k : ℝ) + 3) ^ 6)⁻¹ *
            (3 : ℝ) ^ (-(C * Real.sqrt γ * ((m - m' + k : ℤ) : ℝ)))) * structureFn M e' p m n hmn ≤
            ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦
              vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p) := by
  obtain ⟨ε₀, δcnt, CX, hε₀, hδ, hCX, hTriple⟩ := exists_isRegularityTriple d hd hcstar.1
  obtain ⟨Cα, C₁, K, Γe, hα, hC₁, hK, hΓe, HE⟩ := qilowC_event_with_energy_budget d hcstar.1
  obtain ⟨B, Cc, Cf, C', Γf, H, hB, hCc, hCf, hC', hΓf, hH, HC⟩ :=
    qilowC_cell_numbers_of_one_le d hd hcstar.1 hTriple hCX
  obtain ⟨C₃, D, Ccnt, J, _, hD, hcnt, HB⟩ :=
    qilowB_bad_cell_of_window_tests d hd hcstar ⟨hε₀.1, hε₀.2.trans (by norm_num)⟩
  let A := B / (3 / (200 * Cc))
  let D₀ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5)
  let q := cw / (4 * Real.sqrt d * K2)
  have hcwpos : 0 < cw := hcw.1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast NeZero.pos d
  have hq : 0 < q := by dsimp [q]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hD₀ : 1 ≤ D₀ := Real.one_le_rpow (by norm_num) (by positivity)
  have hD₀pos := zero_lt_one.trans_le hD₀
  obtain ⟨ε, hε, hεbudget, hεq, -⟩ :=
    qilowC_choose_tolerances (C := 1) (εstar := 1) hB hCc hA hD₀pos one_pos one_pos hq 0
  have hεpos : 0 < ε := hε.1
  obtain ⟨b, εmax, _, hεmax, HC⟩ := HC ε hεpos
  obtain ⟨_, _, _, _, _, _, _, ε₂, hε₂, hε₂m, _, _, hε₂q⟩ :=
    qilowC_choose_tolerances (C := C') (εstar := εmax) hB hCc hA hD₀pos hC' hεmax.1 hq 0
  obtain ⟨Ct, hCt, Γb, hΓb, HB⟩ := HB ε₂ ⟨hε₂.1, hε₂.2.trans (by norm_num)⟩
  obtain ⟨jd, hjd⟩ := pow_unbounded_of_one_lt (2 * (1 + Real.sqrt (d : ℝ))) (by norm_num : (1 : ℝ) < 3)
  have hj : 1 + Real.sqrt (d : ℝ) ≤ (3 : ℝ) ^ (jd : ℤ) / 2 := by rw [zpow_natCast]; linarith
  let P := Real.sqrt (d : ℝ) * K2 * (D * C₃ ^ 4)
  have hP : 0 < P := by dsimp [P]; positivity
  obtain ⟨Δ, hΔb, hΔj, _, hreplace⟩ :=
    qilowC_choose_spacing (Creg := 0) le_rfl hP (show 0 < cw / 4 by positivity) (max b (jd + J)) jd
  have hb : b + 10 ≤ Δ := (Nat.add_le_add_right (le_max_left ..) _).trans hΔb
  have hJ : jd + 2 + J ≤ Δ := by have := le_max_right b (jd + J); omega
  have hΔ : 4 ≤ Δ := by omega
  have hΔp : 0 < Δ := by omega
  have hrep : Real.sqrt d * K2 * (D * C₃ ^ 4 * (3 : ℝ) ^ (-(7 / 8 : ℝ) * ((Δ - jd - 2 : ℕ) : ℝ))) ≤ cw / 4 := by
    simpa only [P, mul_assoc] using hreplace
  obtain ⟨Γσ, hΓσ, HS⟩ := qilowC_sigma_scales d hd ⟨hcstar.1, hcstar.2⟩
  obtain ⟨_, _, Hσ⟩ := effectiveDiffusivity_comparisons d
  obtain ⟨Γs, hΓs, Hσ⟩ := Hσ cstar hcstar.1
  let k₀ := max (25 * Δ) (2 * b + 20)
  refine ⟨lowC0 Δ, Cα, C₁, Cα + Cexp, k₀, Δ, lowC0_pos hΔp,
    (lowC0_le_quarter (by omega)).trans (by norm_num), hα, hC₁, by linarith only [hα, hCexp],
    by dsimp [k₀]; omega, by omega, ?_⟩
  intro Cmol hCmol
  let Γ := min Γb (min Γe (min Γf (min Γσ Γs)))
  obtain ⟨γstar, hγstar, hγΓ, Hγ⟩ := qilowC_choose_disorder (Γ := Γ) (cflat := 1)
    (Cα := Cα) (δcnt := δcnt) (CX := CX) (H := H)
    (Ct := Ct) (Cb := Ccnt) (P := (243 : ℝ) ^ d * Ccnt * (3 : ℝ) ^ d)
    (q₁ := q / (6 * Cδ * Cf)) (q₂ := 1) hκ.1 one_pos
    (lt_min hΓb (lt_min hΓe (lt_min hΓf (lt_min hΓσ hΓs.1))))
    (zero_lt_one.trans_le hα) (zero_lt_one.trans_le hCt) (zero_lt_one.trans_le hcnt)
    hδ.1 (zero_lt_one.trans_le hCX) (by positivity) (by positivity) one_pos hΔp
  let cσ := 1 / (18 * Real.sqrt (1 + Cmol))
  let H₀ := max 1 (192 * (3 : ℝ) ^ ((2 + (d : ℝ)) * (b : ℝ)) * B * K * 2)
  let c := 4 / 5 * (cw / 2) ^ (2 : ℝ) * (3 / (200 * Cc) * cσ) * Cs / H₀
  have hcσ : 0 < cσ := by dsimp [cσ]; positivity
  have hH₀ : 0 < H₀ := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨c, γstar, by dsimp only [c]; positivity, hγstar, ?_⟩
  intro γ hγ h M hM hR e' _he p hp hp₂ kin n hν hB1 hB2 m hmn hscale m' y U hU k hk hkmax
  have hγpos : 0 < γ := hγ.1
  have hΓ := hγ.2.trans hγΓ
  have hγb := hΓ.trans (min_le_left Γb _)
  have hγe := hΓ.trans ((min_le_right Γb _).trans (min_le_left Γe _))
  have hγf := hΓ.trans ((min_le_right Γb _).trans ((min_le_right Γe _).trans (min_le_left Γf _)))
  have hγS : γ ≤ min Γσ Γs :=
    ((hΓ.trans (min_le_right Γb _)).trans (min_le_right Γe _)).trans (min_le_right Γf _)
  have hγ₁ : γ ≤ 1 := (hγS.trans (min_le_right ..)).trans (hΓs.2.trans (by norm_num))
  obtain ⟨hh, hh5, _, hdis, htop, hδγ, hcntγ, hγbudget, _⟩ := Hγ γ hγ.1 hγ.2
  have hhℤ : 5 ≤ h := by exact_mod_cast hh5
  have hkin : 5 ≤ kin := by
    dsimp only [kin]
    nlinarith only [hhℤ, le_max_left 2 ⌈C₆ * p / (h : ℝ)⌉]
  have hkΔ : 25 * (Δ : ℤ) ≤ k :=
    (show 25 * (Δ : ℤ) ≤ k₀ by exact_mod_cast (le_max_left (25 * Δ) (2 * b + 20))).trans hk
  have hkb : 2 * (b : ℤ) + 20 ≤ k :=
    (show 2 * (b : ℤ) + 20 ≤ k₀ by exact_mod_cast (le_max_right (25 * Δ) (2 * b + 20))).trans hk
  let L := m' - k
  let s := m' - lowS k
  let T := lowT Δ k
  let good (l : ℤ) (z : Fin d → ℤ) :=
    {ω | ∃ hnl : n ≤ l, LowGoodCell M ω e' p n cw Cδ K2 ε₂ ε₀ δcnt h CX b m l hnl z}
  have hU₀ : U ⊆ cube 0 m := hU.trans (TwoLevel.chainA_cube_subset _ (by omega))
  have hm'm : m' ≤ m := FirstOrder.foGood_scale_le hU₀
  have hs₀ : 0 ≤ lowS k := Int.ediv_nonneg (by omega) (by norm_num)
  have hsm : s ≤ m' := by dsimp only [s]; omega
  have hLs : L ≤ s := by dsimp [L, s, lowS]; omega
  have hLT : lowScale L 0 Δ T + 2 ≤ m := by
    have H := lowScale_top_le hΔp (m' := m') hkb
    simp only [lowScale, L, T, sub_zero] at H ⊢
    omega
  obtain ⟨_, hvolume⟩ := HB γ M hM hR hM.2.2 hγb p hp n e' cw Cδ K2 hcw.1 (zero_le_one.trans hK2)
    δcnt CX ⟨hδγ, hδ.2⟩ (zero_lt_one.trans_le hCX) hcntγ b Δ jd T hb hΔj hJ hj htop hrep h kin hkin
    hB1 hB2 L m (by dsimp only [L]; omega) hLT
  obtain ⟨hfin, hbase⟩ := qilowC_interior_base_cells hLs hsm y
  have hdis' : 2 * Cα * Real.sqrt γ ≤ 1 / (12 * (Δ : ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0 < 12 * (Δ : ℝ))).2
    linarith only [hdis]
  obtain ⟨G, hG, HG⟩ := HE γ hγe M hM hR m m' y hU hm'm Δ hΔ k hkΔ hdis' good
    (hvolume hfin hbase (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne)
  refine ⟨G, hG, ?_⟩
  intro η hη hthreshold ω hω ξ hξ hcharge
  obtain ⟨_, _, hdiscard, hsmall⟩ := HG ω hω ξ hξ
  have hS := HS γ hγ.1 (hγS.trans (min_le_left ..)) M hM hR
  have hbud : D₀ * (ε * Real.sqrt A + C' * ε₂) +
      Cδ * (Cf * γ ^ (1 / 4 : ℝ) * (1 + ε * Real.sqrt A)) ≤ q := by
    have hq₁ : D₀ * ε * Real.sqrt A ≤ q / 3 := by linarith only [hεq]
    have hq₂ : D₀ * C' * ε₂ ≤ q / 3 := by linarith only [hε₂q]
    have hx : ε * Real.sqrt A ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_right hD₀ (show 0 ≤ ε * Real.sqrt A by positivity)
      have hsq : 1 ≤ Real.sqrt (d : ℝ) := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ d by exact_mod_cast NeZero.pos d)
      have hqle : q ≤ 1 := by
        dsimp only [q]
        apply (div_le_one (by positivity)).2
        nlinarith only [hcw.2, one_le_mul_of_one_le_of_one_le hsq hK2]
      linarith only [hh, hq₁, hqle]
    have hγq := (le_div_iff₀ (show 0 < 6 * Cδ * Cf by positivity)).1 hγbudget
    have hf := mul_le_mul (b := q / 6) (d := 2)
      (show Cδ * Cf * γ ^ (1 / 4 : ℝ) ≤ q / 6 by linarith only [hγq])
      (show 1 + ε * Real.sqrt A ≤ 2 by linarith only [hx]) (by positivity) (by positivity)
    linarith only [hq₁, hq₂, hf]
  have hcharged := qgood_charged_cube_of_cell_readouts_of_one_le (B := B) (Cc := Cc) (ε := ε)
    (cw := cw) (b := b) (Cσ := 2) (cσ := cσ) (Cexp := Cexp) (Cs := Cs) (h := (h : ℝ))
    M ω e' ξ hp hp₂ hγ.1.le hγ₁ (by linarith only [hh5]) hmn (by omega)
    y hΔ hkΔ hkb hB hCc hεbudget hcw.1 (zero_le_one.trans hα) hK hcσ
    (zero_le_one.trans hCexp) hCs hη good hU hcharge hthreshold hdiscard
    (fun x hx r hr ↦ (hsmall x hx r hr).2)
  have hbound := hcharged (by
    intro l hl hls
    have hlm : l + 2 ≤ m := by omega
    have hσl : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
    have hmol : molecularRatio M.nu γ cstar (l + 2) ≤ Cmol :=
      (zcells_molecularRatio_mono hγ.1 hcstar.1 (by omega : n ≤ l)).trans
        (hν.trans (div_le_self hCmol (by linarith only [hh5])))
    refine ⟨?_, ?_, hscale l (by omega) (by omega) hlm⟩
    · have hlow := (le_div_iff₀ hσl).2 (hS.2 Cmol hCmol (l + 2) m hlm hmol)
      have he : γ * ((m - (l + 2) : ℤ) : ℝ) = γ * ((m - l : ℤ) : ℝ) + -(2 * γ) := by push_cast; ring
      rw [he, Real.rpow_add three_pos] at hlow
      have h9 : (1 / 9 : ℝ) ≤ 3 ^ (-(2 * γ)) := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
          (show (-2 : ℝ) ≤ -(2 * γ) by linarith only [hγ₁])
        norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_two] at h
        simpa only [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)] using h
      have hs : 0 < Real.sqrt (1 + Cmol) := by positivity
      refine le_trans ?_ hlow
      calc
        _ = (1 / (2 * Real.sqrt (1 + Cmol)) * (3 : ℝ) ^ (γ * ((m - l : ℤ) : ℝ))) * (1 / 9) := by
          dsimp only [cσ]; field_simp; ring
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h9 (by positivity)
    · apply (div_le_iff₀ hσl).2
      have hUpper := ((Hσ γ M hM).2 (hγS.trans (min_le_right ..)) (l + 2) m hlm).2.1
      have hle : (m : ℝ) - ((l + 2 : ℤ) : ℝ) ≤ ((m - l : ℤ) : ℝ) := by push_cast; linarith
      exact hUpper.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left hle hγ.1.le)) (by norm_num)) hσl.le)) (by
    intro l hl hls j hj hgood
    have hlm : l + 2 + b ≤ m := by omega
    have hsubset := qilowC_closure_cube_subset_of_mem_interior
      (show U ≠ Set.univ from fun h ↦ by
        have hc := (cube_isDomain (latticePt m' y) m').2.1.isCompact_closure
        change IsCompact (closure U) at hc
        rw [h, closure_univ] at hc
        exact hc.ne_univ rfl) hls hj
    exact HC M hM hγf hh ω e' ξ hp j hlm (by omega) hcw.1
      (zero_lt_one.trans_le hK2) (zero_le_one.trans hCδ) hε₂.1 hε₂m hA.le hbud
      (hS.1 _ _ (by omega)) ((subset_closure.trans hsubset).trans hU₀) hgood)
  rw [inv_pow] at hbound
  refine le_trans ?_ hbound
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  have hpw := Real.rpow_le_rpow_of_exponent_ge
    (show 0 < cw / 2 by positivity) (show cw / 2 ≤ 1 by linarith only [hcw.2]) hp₂.le
  dsimp only [c, H₀]
  gcongr

/-- Conditional finite-top lower bound in the interior at orders (1<p<2).
The three window inputs are the (B1) and (B2) failure bounds, and the
normalized scale comparison between (l+2) and (m).
The exceptional event is chosen before the charge threshold and the slope. -/
theorem qgood_lower_bound_interior_of_subquadratic_window_tests
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    {C₆ cw Cδ K2 Cexp Cs : ℝ} (_hC₆ : 10 ≤ C₆) (hcw : cw ∈ Set.Ioc 0 1)
    (hCδ : 1 ≤ Cδ) (hK2 : 1 ≤ K2) (hCexp : 1 ≤ Cexp) (hCs : 0 < Cs) :
    ∃ (c₀ Cα C₁ C : ℝ) (k₀ Δ : ℕ), 0 < c₀ ∧ c₀ ≤ 1 ∧ 1 ≤ Cα ∧ 1 ≤ C₁ ∧ 1 ≤ C ∧
      1 ≤ k₀ ∧ 1 ≤ Δ ∧
    ∀ Cmol ≥ (0 : ℝ), ∃ c γstar : ℝ, 0 < c ∧ 0 < γstar ∧
    ∀ γ ∈ Set.Ioc (0 : ℝ) γstar,
      let h := blockLength κ γ
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, vecNorm e' = 1 → ∀ p : ℝ, 1 < p → p < 2 →
      let kin : ℤ := max 2 ⌈C₆ * p / (h : ℝ)⌉ * h + 2
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (h : ℝ) →
      (∀ l : ℤ, n + kin ≤ l → ∀ hnl : n ≤ l, ∀ zQ uJ,
        M.P.toMeasure {ω | ¬ LowBottomOne M ω e' p n cw l hnl zQ uJ} ≤ 1 / 500) →
      (∀ l : ℤ, ∀ hnl : n + 5 ≤ l, ∀ zQ uJ,
        M.P.toMeasure {ω | ¬ LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ} ≤ 1 / 1000) →
      ∀ (m : ℤ) (hmn : n + 2 ≤ m),
      (∀ l : ℤ, n + kin ≤ l → ∀ hnl : n + 2 ≤ l + 2, l + 2 ≤ m →
        ENNReal.ofReal (Cs * (3 : ℝ) ^
          (-(γ * growthExponent d p * (1 + Cexp / (h : ℝ)) * ((m - l : ℤ) : ℝ)))) *
          structureFn M e' p m n hmn ≤ structureFn M e' p (l + 2) n hnl) →
      ∀ (m' : ℤ) (y : Fin d → ℤ),
      let U := cube (latticePt m' y) m'
      U ⊆ cube (0 : Vec d) (m - 2) →
      ∀ k : ℤ, (k₀ : ℤ) ≤ k → k ≤ m' - n - kin →
      ∃ G : Set (ℤ → ShellField d),
        M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * (k : ℝ)))) ∧
        ∀ η > (0 : ℝ),
          C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
            ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
              (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
          ∀ ω ∈ G, ∀ ξ : Vec d, vecNorm ξ = 1 →
          η ≤ vecDot ξ (matVecMul (energyTensor M m U ω) ξ) →
          ENNReal.ofReal (c * η * (((k : ℝ) + 3) ^ 6)⁻¹ *
            (3 : ℝ) ^ (-(C * Real.sqrt γ * ((m - m' + k : ℤ) : ℝ)))) * structureFn M e' p m n hmn ≤
            ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦
              vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p) := by
  obtain ⟨c₀, Cα, C₁, C, k₀, Δ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, H⟩ :=
    qgood_lower_bound_interior_of_subquadratic_window_tests_of_one_le (Cδ := Cδ) (K2 := K2) d hd hcstar hκ _hC₆ hcw
      hCδ hK2 hCexp hCs
  refine ⟨c₀, Cα, C₁, C, k₀, Δ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun Cmol hCmol ↦ ?_⟩
  obtain ⟨c, γstar, hc, hγ, H⟩ := H Cmol hCmol
  exact ⟨c, γstar, hc, hγ, fun γ h M hM hR e' he p hp ↦ H γ h M hM hR e' he p hp.le⟩

end QuenchedIntermittency
