module

public import QuenchedIntermittency.Lower.Cells.Good
public import QuenchedIntermittency.Lower.Cells.Index
public import QuenchedIntermittency.Lower.Cells.Scales
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.energyTensor
import QuenchedIntermittency.Ext.UpdB.OrderLimits.Charged
import QuenchedIntermittency.Lower.Bad.Assembly
import QuenchedIntermittency.Lower.Main.CellNumbers
import QuenchedIntermittency.Lower.Main.Constants
import QuenchedIntermittency.Lower.Main.GoodEvent
import QuenchedIntermittency.Lower.Main.Interior
import QuenchedIntermittency.Lower.Main.SigmaRatio
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Corollaries.DissPair.Energy
import IntermittentField.Zero.Cells.Seq

/-! # The interior lower bound from the window tests, without a pressure range

§11, Step 8.5. The proof of the interior lower bound uses the order only through the two window
tests of a cell and through the comparison of the structure function of the window with that of the
domain. Here the three are hypotheses at the scales `l` with `l + 2 ≤ m`, for every order `p ≥ 2`.
No constant depends on the order, and the event is chosen before the slope and the energy threshold. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- The moment constant of the interior bound is a `p`-th power, uniformly in `p ≥ 2`. -/
private theorem order_interior_constant {p a b η : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hη : 0 ≤ η) :
    (4 / 5 * a * Real.sqrt b) ^ p * η ^ (p / 2) ≤ 4 / 5 * a ^ p * (b * η) ^ (p / 2) := by
  have h : (4 / 5 : ℝ) ^ p ≤ 4 / 5 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num)
        (show 1 ≤ p by linarith)
  rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg b), Real.mul_rpow (by norm_num) ha,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hb, show 1 / 2 * p = p / 2 by ring, Real.mul_rpow hb hη]
  calc _ = (4 / 5 : ℝ) ^ p * (a ^ p * (b ^ (p / 2) * η ^ (p / 2))) := by ring
    _ ≤ 4 / 5 * (a ^ p * (b ^ (p / 2) * η ^ (p / 2))) := by gcongr
    _ = _ := by ring

/-- The error budget of a good cell. -/
private theorem order_interior_budget {D q ε s C' ε₂ Cδ Cf g : ℝ} (hD : 1 ≤ D) (hq : q ≤ 1)
    (hs : 0 ≤ ε * s) (h₁ : D * ε * s ≤ q / 3) (h₂ : D * C' * ε₂ ≤ q / 3) (hCδ : 0 < Cδ)
    (hCf : 0 < Cf) (hg₀ : 0 ≤ g) (hg : g ≤ q / (6 * Cδ * Cf)) :
    D * (ε * s + C' * ε₂) + Cδ * (Cf * g * (1 + ε * s)) ≤ q := by
  have hx : ε * s ≤ 1 := by
    have := mul_nonneg (sub_nonneg.2 hD) hs
    linarith only [this, h₁, hq]
  have h₃ := (le_div_iff₀ (by positivity : 0 < 6 * Cδ * Cf)).1 hg
  have h₄ : Cδ * Cf * g * (1 + ε * s) ≤ Cδ * Cf * g * 2 := by
    gcongr
    linarith only [hx]
  linarith only [h₁, h₂, h₃, h₄]

/-- The interior lower bound at every order `p ≥ 2`, from the two window tests and the comparison
`A · S_p(m; n) ≤ S_p(l + 2; n)` at the scales `l` with `l + 2 ≤ m`. -/
theorem order_lower_interior_of_window_tests (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) {cw Cδ K2 : ℝ} (hcw : cw ∈ Set.Ioc 0 1)
    (hCδ : 1 ≤ Cδ) (hK2 : 1 ≤ K2) :
    ∃ (c₀ Cα C₁ c γstar : ℝ) (k₀ Δ : ℕ), 0 < c₀ ∧ c₀ ≤ 1 ∧ 1 ≤ Cα ∧
      1 ≤ C₁ ∧ 0 < c ∧ 0 < γstar ∧ 1 ≤ Δ ∧
    ∀ γ ∈ Set.Ioc 0 γstar, ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (e' : Vec d) (p : ℝ), 2 ≤ p → ∀ n kin : ℤ, 5 ≤ kin →
      molecularRatio M.nu γ cstar (n + 2) ≤ 1 → ∀ (m : ℤ) (hmn : n + 2 ≤ m),
      (∀ l : ℤ, n + kin ≤ l → l + 2 ≤ m → ∀ hnl : n ≤ l, ∀ zQ uJ,
        M.P.toMeasure {ω | ¬ LowBottomOne M ω e' p n cw l hnl zQ uJ} ≤ 1 / 500) →
      (∀ l : ℤ, ∀ hnl : n + 5 ≤ l, l + 2 ≤ m → ∀ zQ uJ,
        M.P.toMeasure {ω | ¬ LowBottomTwo M ω e' p n Cδ K2 l (by omega) zQ uJ} ≤ 1 / 1000) →
      ∀ (m' : ℤ) (y : Fin d → ℤ), cube (latticePt m' y) m' ⊆ cube (0 : Vec d) (m - 2) →
      ∀ k : ℤ, (k₀ : ℤ) ≤ k → k ≤ m' - n - kin → ∀ A : ℝ≥0∞,
      (∀ l : ℤ, m' - k ≤ l → l + 2 ≤ m → ∀ hnl : n + 2 ≤ l + 2,
        A * structureFn M e' p m n hmn ≤ structureFn M e' p (l + 2) n hnl) →
      ∃ G : Set (ℤ → ShellField d),
        M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * k))) ∧
        ∀ η > (0 : ℝ),
          C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
            ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
              (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
          ∀ ω ∈ G, ∀ ξ : Vec d, vecNorm ξ = 1 →
          η ≤ vecDot ξ (matVecMul (energyTensor M m (cube (latticePt m' y) m') ω) ξ) →
          ENNReal.ofReal (c ^ p * η ^ (p / 2)) * (A * structureFn M e' p m n hmn) ≤
            ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦
              vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p) := by
  obtain ⟨ε₀, δcnt, CX, hε₀, hδ, hCX, hTriple⟩ := exists_isRegularityTriple d hd hcstar.1
  obtain ⟨Cα, C₁, K, Γe, hα, hC₁, -, hΓe, HE⟩ := qilowC_event_with_energy_budget d hcstar.1
  obtain ⟨B, Cc, Cf, C', Γf, H, hB, hCc, hCf, hC', hΓf, -, HC⟩ :=
    qilowC_cell_numbers d hd hcstar.1 hTriple hCX
  obtain ⟨C₃, D, Ccnt, J, _, hD, hcnt, HB⟩ :=
    qilowB_bad_cell_of_window_tests_below d hd hcstar ⟨hε₀.1, hε₀.2.trans (by norm_num)⟩
  obtain ⟨Γσ, hΓσ, HS⟩ := qilowC_sigma_scales d hd ⟨hcstar.1, hcstar.2⟩
  have hcw₀ := hcw.1
  have hd₁ : 1 ≤ Real.sqrt (d : ℝ) :=
    Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hq : 0 < cw / (4 * Real.sqrt d * K2) := by positivity
  have hq₁ : cw / (4 * Real.sqrt d * K2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [hcw.2, one_le_mul_of_one_le_of_one_le hd₁ hK2]
  have hA : 0 < B / (3 / (200 * Cc)) := by positivity
  have hD₀ : 1 ≤ (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) := Real.one_le_rpow (by norm_num) (by positivity)
  obtain ⟨ε, hε, hεB, hεq, -⟩ := qilowC_choose_tolerances (C := 1) (εstar := 1) hB hCc hA
    (zero_lt_one.trans_le hD₀) one_pos one_pos hq 0
  obtain ⟨b, εmax, -, hεmax, HC⟩ := HC ε hε.1
  obtain ⟨-, -, -, -, -, -, -, ε₂, hε₂, hε₂m, -, -, hε₂q⟩ := qilowC_choose_tolerances (C := C')
    (εstar := εmax) hB hCc hA (zero_lt_one.trans_le hD₀) hC' hεmax.1 hq 0
  obtain ⟨Ct, hCt, Γb, hΓb, HB⟩ := HB ε₂ ⟨hε₂.1, hε₂.2.trans (by norm_num)⟩
  obtain ⟨jd, hjd⟩ :=
    pow_unbounded_of_one_lt (2 * (1 + Real.sqrt (d : ℝ))) (by norm_num : (1 : ℝ) < 3)
  obtain ⟨Δ, hΔb, hΔj, -, hrep⟩ := qilowC_choose_spacing (Creg := 0) le_rfl
    (show 0 < Real.sqrt d * K2 * (D * C₃ ^ 4) by positivity) (show 0 < cw / 4 by positivity)
    (b + jd + J) jd
  have hΔp : 0 < Δ := by omega
  obtain ⟨γstar, hγstar, hγΓ, Hγ⟩ := qilowC_choose_disorder (κ := 3 / 4) (cflat := 1) (H := H)
    (Γ := min Γb (min Γe (min Γf Γσ))) (P := (243 : ℝ) ^ d * Ccnt * (3 : ℝ) ^ d)
    (q₁ := cw / (4 * Real.sqrt d * K2) / (6 * Cδ * Cf)) (by norm_num) one_pos
    (lt_min hΓb (lt_min hΓe (lt_min hΓf hΓσ))) (zero_lt_one.trans_le hα)
    (zero_lt_one.trans_le hCt) (zero_lt_one.trans_le hcnt) hδ.1 (zero_lt_one.trans_le hCX)
    (by positivity) (by positivity) one_pos hΔp
  set b₀ := 3 / (200 * Cc) * (1 / (2 * Real.sqrt (1 + 1))) with hb₀
  have hb₀' : 0 < b₀ := by positivity
  refine ⟨lowC0 Δ, Cα, C₁, 4 / 5 * (cw / 2) * Real.sqrt b₀, γstar, max (25 * Δ) (2 * b + 20), Δ,
    lowC0_pos hΔp, (lowC0_le_quarter hΔp).trans (by norm_num), hα, hC₁, by positivity, hγstar, hΔp, ?_⟩
  intro γ hγ M hM hR e' p hp n kin hkin hmol m hmn hB1 hB2 m' y hU k hk hkmax A hscale
  have hΓ := hγ.2.trans hγΓ
  simp only [le_min_iff] at hΓ
  obtain ⟨hγb, hγe, hγf, hγσ⟩ := hΓ
  obtain ⟨hh, -, -, hdis, htop, hδγ, hcntγ, hγq, -⟩ := Hγ γ hγ.1 hγ.2
  have hS := HS γ hγ.1 hγσ M hM hR
  have hk' : 25 * (Δ : ℤ) ≤ k ∧ 2 * (b : ℤ) + 20 ≤ k := by push_cast at hk; omega
  have hUm : cube (latticePt m' y) m' ⊆ cube 0 m :=
    hU.trans (TwoLevel.chainA_cube_subset _ (show m - 2 ≤ m by omega))
  have hm'm : m' ≤ m := FirstOrder.foGood_scale_le hUm
  have htopT := lowScale_top_le hΔp (m' := m') hk'.2
  have hs : 0 ≤ lowS k := Int.ediv_nonneg (by omega) (by norm_num)
  obtain ⟨-, hvolume⟩ := HB γ M hM hR hM.2.2 hγb p (by linarith only [hp]) n e' cw Cδ K2 hcw.1
    (zero_le_one.trans hK2) δcnt CX ⟨hδγ, hδ.2⟩ (zero_lt_one.trans_le hCX) hcntγ b Δ jd (lowT Δ k)
    (by omega) hΔj (by omega) (by rw [zpow_natCast]; linarith only [hjd]) htop
    (by simpa only [mul_assoc] using hrep) (blockLength (3 / 4) γ) kin hkin (m' - k) m hB1 hB2
    (by omega) (by unfold lowScale at htopT ⊢; omega)
  obtain ⟨hfin, hbase⟩ := qilowC_interior_base_cells (L := m' - k) (s := m' - lowS k) (m' := m')
    (by unfold lowS; omega) (by omega) y
  obtain ⟨G, hG, HG⟩ := HE γ hγe M hM hR m m' y hU hm'm Δ (by omega) k hk'.1
    ((le_div_iff₀ (by positivity)).2 (by linarith only [hdis])) _
    (hvolume hfin hbase (volume_cube_pos _ _).ne' (volume_cube_lt_top _ _).ne)
  refine ⟨G, hG, fun η hη hbud ω hω ξ hξ hcharge ↦ ?_⟩
  obtain ⟨-, -, hdisc, -⟩ := HG ω hω ξ hξ
  have hσm : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hvol : volume.real (cube (latticePt m' y) m') = ((3 : ℝ) ^ m') ^ d :=
    TwoLevel.chain_volume_cube _ _
  have hf : (fun x ↦ M.nu * vecNormSq (solutionGrad (cube 0 m) (cube_isDomain 0 m)
      (coeffField M.nu m ω) (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1)
      ξ 0 x)) = fun x ↦ sigmaBar M m * dpairF M m ξ ω x := by
    funext x
    simp only [dpairF]
    field_simp
  have hint := ((dpairF_integrableOn M m ξ ω).mono_set hUm).const_mul (sigmaBar M m)
  have hmass : η * (sigmaBar M m * ((3 : ℝ) ^ m') ^ d) ≤
      ∫ x in cube (latticePt m' y) m', sigmaBar M m * dpairF M m ξ ω x := by
    rw [integral_const_mul, dpairF_setIntegral M m ξ ω hUm]
    calc _ = sigmaBar M m * (((3 : ℝ) ^ m') ^ d * η) := by ring
      _ ≤ _ := by gcongr
  rw [← hf] at hint hmass
  have hdisc' := hdisc.trans (b := _) (c := 1 / 5 * ∫ x in cube (latticePt m' y) m', M.nu *
      vecNormSq (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0 x)) (by
    rw [hvol]
    have h := mul_le_mul_of_nonneg_left hbud (show 0 ≤ sigmaBar M m * ((3 : ℝ) ^ m') ^ d by positivity)
    linarith only [h, hmass])
  have hres := order_charged_moment (n := n) ω y (by omega) hk'.1 hk'.2 (by omega) _
    (fun x ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)) hint hdisc'
    (F := fun z ↦ vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p)
    (fun z ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) hB hCc hεB hp hcw.1.le hσm.le hη.le hmass
    (σ := fun l ↦ sigmaBar M (l + 2)) (ρ := 1 / (2 * Real.sqrt (1 + 1)))
    (S := fun l ↦ if h : n + 2 ≤ l + 2 then structureFn M e' p (l + 2) n h else ⊤)
    (S₀ := A * structureFn M e' p m n hmn) (by positivity) ?_ ?_
  · refine (mul_le_mul_left ?_ _).trans hres
    apply ENNReal.ofReal_le_ofReal
    refine (order_interior_constant hp (by positivity) hb₀'.le hη.le).trans_eq ?_
    rw [hb₀]
    ring_nf
  · intro l hl hls
    have hσl : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
    have hnl : n + 2 ≤ l + 2 := by omega
    refine ⟨hσl, ?_, ?_⟩
    · refine le_trans ?_ ((le_div_iff₀ hσl).2 (hS.2 1 zero_le_one (l + 2) m (by omega)
        ((zcells_molecularRatio_mono hγ.1 hcstar.1 (by omega : n ≤ l)).trans hmol)))
      refine le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) ?_)
      exact mul_nonneg hγ.1.le (by exact_mod_cast (by omega : 0 ≤ m - (l + 2)))
    · simp only [dite_eq_left hnl]
      exact hscale l hl (by omega) hnl
  · intro l hl hls j hj hgood
    have hnl : n + 2 ≤ l + 2 := by omega
    simp only [dite_eq_left hnl]
    exact HC M hM hγf hh ω e' ξ hp j (by omega) (by omega) hcw.1 (zero_lt_one.trans_le hK2)
      (zero_le_one.trans hCδ) hε₂.1 hε₂m hA.le
      (order_interior_budget hD₀ hq₁ (mul_nonneg hε.1.le (Real.sqrt_nonneg _)) hεq hε₂q
        (zero_lt_one.trans_le hCδ) hCf (Real.rpow_nonneg hγ.1.le _) hγq)
      (hS.1 _ _ (by omega)) (hj.trans hUm) hgood

end QuenchedIntermittency
