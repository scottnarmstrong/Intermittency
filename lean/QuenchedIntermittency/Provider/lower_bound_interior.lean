module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.structureFn

import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Corollaries.DissPair.Energy
import QuenchedIntermittency.Lower.Main.CellNumbers
import QuenchedIntermittency.Lower.Main.Constants
import QuenchedIntermittency.Lower.Main.GoodEvent
import QuenchedIntermittency.Lower.Main.GoodScale
import QuenchedIntermittency.Lower.Main.Interior
import QuenchedIntermittency.Lower.Main.MomentConstant
import QuenchedIntermittency.Lower.Main.MomentScale
import QuenchedIntermittency.Lower.Main.ScaleMoment
import QuenchedIntermittency.Lower.Main.SigmaRatio
import AnomalousScaling.FirstOrder.Good.Cubes
import IntermittentField.Zero.Cells.Seq

/-! Proof of `QuenchedIntermittency.lower_bound_interior` (Theorem 3.1, `05-lower.tex:36-43`): the
constants come from the good-event, cell-number and moment-scale statements of `Lower/Main/`, and
the energy selection, the cell numbers and the moment comparison combine as in the proof. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Theorem 3.1 (lower bound in the interior, `01-statements.tex:108–121`). The constants
`c_♭, c₀ ∈ (0,1]`, `C_exp, C_α, C₆, C₁ ≥ 1` and the integers `k₀, Δ ≥ 1` depend only on the data
(`d, c*, κ`) and are chosen before `C_mol`; `c_s ∈ (0,1]` and `γ_* > 0` depend on the data and
`C_mol`. The event `𝖦` depends on `e′, p, n, ν, m, U, k` and on nothing quantified after it: not on
the slope `ξ` ("defined without reference to any slope", `01-statements.tex:117`) and not on `η`
(the event of the proof, `05-lower.tex:36`, is defined before `η` is used). -/
theorem lower_bound_interior (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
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
                (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p) :=
  by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨ε₀, δcnt, CX, Cα, C₆, cw, cflat₀, Cδ, K2, hε₀, hδ, hCX, htriple, hCα, hC₆, hcw, hcw1,
    hcf, hcf1, hCδ, hK2, Hge⟩ := qilowC_good_event d hd hcstar hκ
  have hc := hcstar.1
  obtain ⟨B, Cc, Cf, C', Γf, Hf, hB, hCc, hCf, hC', hΓf, hHf, Hcell⟩ :=
    qilowC_cell_numbers d hd hc htriple hCX
  obtain ⟨cms, Cexp, Cr, hcms, hcms1, hCexp, hCr, Hms⟩ := qilowC_moment_scale d hd hcstar hκ
  obtain ⟨γσ, hγσ, Hσ⟩ := qilowC_sigma_scales d hd hcstar
  have hK2' : 0 < K2 := by linarith
  have hCδ' : 0 < Cδ := by linarith
  have hsd : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ d)
  have hq : 0 < cw / (4 * Real.sqrt d * K2) := div_pos hcw (by positivity)
  set D : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * 5) with hDdef
  set q : ℝ := cw / (4 * Real.sqrt d * K2) with hqdef
  set A : ℝ := B / (3 / (200 * Cc)) with hAdef
  have hD1 : 1 ≤ D := Real.one_le_rpow (by norm_num) (by positivity)
  have hA : 0 < A := by positivity
  have hq1 : q ≤ 1 := by
    rw [hqdef, div_le_one (by positivity)]
    have := one_le_mul_of_one_le_of_one_le hsd hK2
    linarith
  obtain ⟨ε₁, ⟨hε₁0, hε₁4⟩, hε₁B, hDq, -⟩ := qilowC_choose_tolerances (C := 1) (εstar := 1) hB hCc
    hA (zero_lt_one.trans_le hD1) one_pos one_pos hq 0
  obtain ⟨b, εmax, hb4, ⟨hεm0, hεm4⟩, Hc⟩ := Hcell ε₁ hε₁0
  obtain ⟨_, _, _, _, _, _, _, ε₂, ⟨hε₂0, hε₂4⟩, hε₂m, _, _, hDC⟩ :=
    qilowC_choose_tolerances (C := C') (εstar := εmax) hB hCc hA (zero_lt_one.trans_le hD1) hC'
      hεm0 hq 0
  obtain ⟨Δ, k₀, C₁, hΔ4, hk25, hkb, hC₁, Hge'⟩ := Hge b ε₂ ⟨hε₂0, by linarith⟩
  have hΔ0 : 0 < Δ := by omega
  refine ⟨min cflat₀ cms, lowC0 Δ, Cexp, Cα, C₆, C₁, k₀, Δ, lt_min hcf hcms,
    (min_le_left ..).trans hcf1, lowC0_pos hΔ0, (lowC0_le_quarter hΔ0).trans (by norm_num), hCexp,
    hCα, by linarith, hC₁, by omega, hΔ0, ?_⟩
  intro Cmol hCmol
  obtain ⟨Γge, hΓge, Hge2⟩ := Hge' Cmol hCmol
  obtain ⟨Γms, ⟨hΓms, hΓms1⟩, Hms2⟩ := Hms Cmol hCmol
  obtain ⟨γstar, hγstar, hγΘ, Hγ⟩ := qilowC_choose_disorder (κ := κ) (cflat := min cflat₀ cms)
    (Γ := min Γf (min Γge (min Γms γσ))) (Cα := Cα) (Ct := 1) (Cb := 1) (δcnt := δcnt) (CX := CX)
    (P := 1) (q₁ := q / (6 * Cδ * Cf)) (q₂ := 1) (H := Hf) hκ.1 (lt_min hcf hcms)
    (lt_min hΓf (lt_min hΓge (lt_min hΓms hγσ))) (by linarith) one_pos one_pos hδ.1
    (by linarith) one_pos (by positivity) one_pos hΔ0
  set c₁ : ℝ := 3 / (200 * Cc) with hc₁def
  have hc₁ : 0 < c₁ := by positivity
  have hs1 : 0 < Real.sqrt (1 + Cmol) := Real.sqrt_pos.2 (by linarith)
  set c₂ : ℝ := c₁ / (2 * Real.sqrt (1 + Cmol)) with hc₂def
  have hc₂ : 0 < c₂ := by positivity
  set c₃ : ℝ := min 1 (4 / 5 * (cw / 2) * Real.sqrt c₂ / 3) with hc₃def
  have hc₃ : 0 < c₃ := lt_min one_pos (by positivity)
  refine ⟨c₃ / Cr, γstar, div_pos hc₃ (by linarith), ?_, hγstar, ?_⟩
  · rw [div_le_one (by linarith)]
    exact (min_le_left ..).trans hCr
  intro γ hγ hγs h pflat M hM hR e' he p hp hpf kin n hν m hl m' y hU hkin k hk hkmax
  have hγΘ' := hγs.trans hγΘ
  have hγf : γ ≤ Γf := hγΘ'.trans (min_le_left ..)
  have hγg : γ ≤ Γge := hγΘ'.trans ((min_le_right ..).trans (min_le_left ..))
  have hγm : γ ≤ Γms :=
    hγΘ'.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hγσ' : γ ≤ γσ :=
    hγΘ'.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨hHh, h5, -, -, -, -, -, hq14, -⟩ := Hγ γ hγ hγs
  have hh0 : 0 ≤ (blockLength κ γ : ℝ) := by linarith
  have hpmax : p ≤ cflat₀ * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    hpf.trans (mul_le_mul_of_nonneg_right (min_le_left ..)
      (Real.rpow_nonneg (mul_nonneg hγ.le hh0) _))
  obtain ⟨G, hGm, hGE⟩ := Hge2 γ hγ hγg M hM hR e' he p hp hpmax n hν m m' y hU k hk hkmax
  refine ⟨G, hGm, ?_⟩
  intro η hη hbud ω hω ξ hξ hηξ
  have hσm : 0 < sigmaBar M m := (Annealed.sigmaBar M m).2
  have hk0 : 0 ≤ k := by omega
  have hkΔ : 25 * (Δ : ℤ) ≤ k := by
    have : 25 * (Δ : ℤ) ≤ k₀ := by exact_mod_cast hk25
    omega
  have hkb' : 2 * (b : ℤ) + 20 ≤ k := by
    have : 2 * (b : ℤ) + 20 ≤ k₀ := by exact_mod_cast hkb
    omega
  have hUm : cube (latticePt m' y) m' ⊆ cube 0 m :=
    hU.trans (TwoLevel.chainA_cube_subset 0 (by omega))
  have hUne : cube (latticePt m' y) m' ≠ Set.univ := by
    have hc : IsCompact (closure (cube (latticePt m' y) m')) :=
      (cube_isDomain (latticePt m' y) m').2.1.isCompact_closure
    intro he
    rw [he, closure_univ] at hc
    exact hc.ne_univ rfl
  have hm'm : m' ≤ m := FirstOrder.foGood_scale_le hUm
  let grad := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
  let f : Vec d → ℝ := fun x ↦ M.nu * vecNormSq (grad x)
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  have hfU : ∀ x, f x = sigmaBar M m * dpairF M m ξ ω x := fun x ↦ by
    simp only [f, grad, dpairF]
    field_simp
  have hfint : IntegrableOn f (cube (latticePt m' y) m') := by
    have : f = fun x ↦ sigmaBar M m * dpairF M m ξ ω x := funext hfU
    rw [this]
    exact ((dpairF_integrableOn M m ξ ω).mono_set hUm).const_mul _
  have hPm : 0 < ((3 : ℝ) ^ m') ^ d := by positivity
  have hY : η * (sigmaBar M m * ((3 : ℝ) ^ m') ^ d) ≤ ∫ x in cube (latticePt m' y) m', f x := by
    have h1 : ∫ x in cube (latticePt m' y) m', f x =
        sigmaBar M m * (((3 : ℝ) ^ m') ^ d *
          vecDot ξ (matVecMul (energyTensor M m (cube (latticePt m' y) m') ω) ξ)) := by
      rw [← dpairF_setIntegral M m ξ ω hUm, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall hfU)
    rw [h1]
    calc η * (sigmaBar M m * ((3 : ℝ) ^ m') ^ d) = sigmaBar M m * (((3 : ℝ) ^ m') ^ d * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hηξ hPm.le) hσm.le
  let good (l : ℤ) (z : Fin d → ℤ) : Set (ℤ → ShellField d) :=
    {ω | ∃ hnl : n ≤ l, LowGoodCell M ω e' p n cw Cδ K2 ε₂ ε₀ δcnt (blockLength κ γ) CX b m l hnl z}
  obtain ⟨hfin1, hfin2, hdisc⟩ := hGE ω hω ξ hξ
  have hdisc' : (∫ x in cube (latticePt m' y) m' \ lowInteriorRegion (cube (latticePt m' y) m') (m' - lowS k), f x) +
      (∫ x in lowBadRegion (m' - k) (lowInteriorRegion (cube (latticePt m' y) m') (m' - lowS k))
        (lowBadCellEvent (m' - k) Δ (lowT Δ k) good) ω, f x) ≤
      1 / 5 * ∫ x in cube (latticePt m' y) m', f x := by
    refine hdisc.trans ?_
    have hvol : volume.real (cube (latticePt m' y) m') = ((3 : ℝ) ^ m') ^ d :=
      TwoLevel.chain_volume_cube _ _
    rw [hvol]
    calc _ = (sigmaBar M m * ((3 : ℝ) ^ m') ^ d) * (C₁ * ((k : ℝ) + 3) ^ 12 *
            (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
            ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
              (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ)))))) := by ring
      _ ≤ (sigmaBar M m * ((3 : ℝ) ^ m') ^ d) * (η / 5) :=
          mul_le_mul_of_nonneg_left hbud (by positivity)
      _ ≤ _ := by linarith only [hY]
  have hS0 : 0 ≤ lowS k := by unfold lowS; omega
  have hLs : m' - k ≤ m' - lowS k := by unfold lowS; omega
  have hsm : m' - lowS k ≤ m' := by omega
  have hT : 0 < lowT Δ k := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have := le_mul_lowT hΔ4 hkΔ
    rw [h0] at this
    simp at this
    omega
  have htop := lowScale_top_le hΔ0 (m' := m') hkb'
  have hlle : ∀ t : Fin (lowT Δ k), lowScale (m' - k) 0 Δ (t.val + 1) + 2 + b ≤ m' - lowS k := by
    intro t
    have h1 : ((t.val : ℤ) + 1) * Δ ≤ (lowT Δ k : ℤ) * Δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast t.2) (by positivity)
    unfold lowScale at htop ⊢
    push_cast at htop ⊢
    linarith only [htop, h1]
  have hlt : ∀ t : Fin (lowT Δ k), lowScale (m' - k) 0 Δ (t.val + 1) ≤ m' - lowS k :=
    fun t ↦ by have := hlle t; omega
  obtain ⟨t, Gs, hGs, hE⟩ :=
    qilowC_select_energy_scale ω y hT hLs hsm hlt good f hf0 hfint hdisc'
  have hlb := hlle t
  have hlL : m' - k + Δ ≤ lowScale (m' - k) 0 Δ (t.val + 1) := by
    have h2 : (0 : ℤ) ≤ (t.val : ℤ) * Δ := by positivity
    unfold lowScale
    push_cast
    linarith only [h2]
  have hln := lowScale_one_ge (Δ := Δ) hkmax
  unfold lowScale at hln
  push_cast at hln
  generalize lowScale (m' - k) 0 Δ (t.val + 1) = l at hGs hE hlb hlL
  have hb5 : (5 : ℤ) ≤ blockLength κ γ := by exact_mod_cast h5
  have hkin2 : 2 * blockLength κ γ + 2 ≤ kin := by
    have := mul_le_mul_of_nonneg_right (le_max_left 2 ⌈C₆ * p / (blockLength κ γ : ℝ)⌉)
      (by omega : (0 : ℤ) ≤ blockLength κ γ)
    simp only [kin]
    linarith only [this]
  have hn5 : n + 5 ≤ l := by omega
  have hsubj : ∀ j ∈ Gs, cube (latticePt l j) (l + 2 + b) ⊆ cube (latticePt m' y) m' := fun j hj ↦
    subset_closure.trans (qilowC_closure_cube_subset_of_mem_interior hUne (by omega) (hGs j hj).1)
  have hbudget : D * (ε₁ * Real.sqrt A + C' * ε₂) +
      Cδ * (Cf * γ ^ (1 / 4 : ℝ) * (1 + ε₁ * Real.sqrt A)) ≤ q := by
    have hX0 : 0 ≤ ε₁ * Real.sqrt A := by positivity
    have hX : ε₁ * Real.sqrt A ≤ 1 := by
      have := mul_nonneg (sub_nonneg.2 hD1) hX0
      linarith only [this, hDq, hq1]
    have hW : Cδ * Cf * γ ^ (1 / 4 : ℝ) ≤ q / 6 :=
      calc Cδ * Cf * γ ^ (1 / 4 : ℝ) ≤ Cδ * Cf * (q / (6 * Cδ * Cf)) :=
            mul_le_mul_of_nonneg_left hq14 (by positivity)
        _ = q / 6 := by field_simp
    have := mul_le_mul hW (by linarith only [hX] : 1 + ε₁ * Real.sqrt A ≤ 2) (by positivity)
      (by positivity)
    linarith only [hDq, hDC, this]
  have hσ2 : sigmaBar M (l + 2) ≤ 2 * sigmaBar M (l + 2 + b) :=
    (Hσ γ hγ hγσ' M hM hR).1 _ _ (by omega)
  have hcell : ∀ j ∈ Gs, ∃ r Mq : ℝ, 0 ≤ r ∧ 0 ≤ Mq ∧
      ∫ x in cube (latticePt l j) l, f x ≤
        16 * Cc * (sigmaBar M (l + 2) * ((3 : ℝ) ^ l) ^ d * (1 / 12 * r ^ 2 + ε₁ ^ 2 * Mq ^ 2)) ∧
      sigmaBar M (l + 2) * Mq ^ 2 ≤ B * ((∫ x in cube (latticePt l j) (l + 2 + b), f x) /
        ((3 : ℝ) ^ (l + 2 + b)) ^ d) ∧
      (Mq ^ 2 ≤ A * r ^ 2 →
        ENNReal.ofReal (4 / 5 * (cw * r / 2) ^ p) * structureFn M e' p (l + 2) n (by omega) ≤
          ENNReal.ofReal (cellAvg (lowCellsOf n l j) fun z ↦ Book.Ch02.vecNorm
            (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p)) :=
    fun j hj ↦ Hc M hM hγf hHh ω e' ξ hp j (by omega) hn5 hcw hK2' hCδ'.le hε₂0 hε₂m hA.le
      hbudget hσ2 ((hsubj j hj).trans hUm) (hGs j hj).2
  have hσl : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  have hS := qilowC_scale_moment (d := d) (n := n) (l := l) (m' := m') (L := l + 2 + b)
    (k := b + 2) (by omega) (by omega) (by push_cast; ring) y hf0 hfint
    (fun z ↦ Book.Ch02.vecNorm
      (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p)
    (fun z ↦ Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _)
    (structureFn M e' p (l + 2) n (by omega)) hB hCc hAdef hε₁B hp hcw.le hσl hσm.le hη.le Gs
    hsubj hE hY hcell
  have hmol : molecularRatio M.nu γ cstar (l + 2) ≤ Cmol :=
    (zcells_molecularRatio_mono (nb := n) (n := l) hγ hc (by omega)).trans
      (hν.trans (div_le_self hCmol (by linarith only [h5])))
  have hρ : 1 / (2 * Real.sqrt (1 + Cmol)) * (3 : ℝ) ^ (γ * (((m - l : ℤ) : ℝ) - 2)) ≤
      sigmaBar M m / sigmaBar M (l + 2) := by
    have h1 := (Hσ γ hγ hγσ' M hM hR).2 Cmol hCmol (l + 2) m (by omega) hmol
    have hexp : γ * (((m - l : ℤ) : ℝ) - 2) = γ * ((m - (l + 2) : ℤ) : ℝ) := by push_cast; ring
    rw [hexp, le_div_iff₀ hσl]
    exact h1
  have hγ1 : γ ≤ 1 := hγm.trans (hΓms1.trans (by norm_num))
  have hconst := qilowC_moment_constant (p := p) (γ := γ) (η := η) (L := ((m - l : ℤ) : ℝ))
    (cw := cw) (c₁ := c₁) (ρ := sigmaBar M m / sigmaBar M (l + 2)) (Cmol := Cmol) (c := c₃)
    hp hγ1 hη.le hcw.le hc₁ hCmol hρ hc₃.le (min_le_right ..)
  have hcell2 : ENNReal.ofReal (c₃ ^ p * η ^ (p / 2) * (3 : ℝ) ^ (γ * (p / 2) * ((m - l : ℤ) : ℝ))) *
      structureFn M e' p (l + 2) n (by omega) ≤
      ENNReal.ofReal (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt m' y) m'}
        fun z ↦ Book.Ch02.vecNorm
          (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p) :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hconst) le_rfl).trans hS
  have hpM : p ≤ cms * (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    hpf.trans (mul_le_mul_of_nonneg_right (min_le_right ..)
      (Real.rpow_nonneg (mul_nonneg hγ.le hh0) _))
  have hscale := Hms2 ⟨hγ, hγm, hp, hpM⟩ M hM hR n hν e' he (m := m) (l := l) (kin := kin) hl
    (by omega) (by omega) (by omega) (by omega)
  have hLD : ((m - l : ℤ) : ℝ) ≤ ((m - m' + k : ℤ) : ℝ) := by
    exact_mod_cast (by omega : m - l ≤ m - m' + k)
  exact qilowC_moment_substitution hd hp hγ.le (by linarith only [h5]) hCexp hc₃.le
    (by linarith only [hCr]) hη.le hLD hscale hcell2

end

end QuenchedIntermittency.Provider
