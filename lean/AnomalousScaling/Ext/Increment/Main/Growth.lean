module

public import AnomalousScaling.Ext.Increment.PointValues
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.meanSlope
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.residueScale_ge_base
public import AnomalousScaling.Frozen.residueScale_step
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Exports.AlmostMonotone
import AnomalousScaling.Ext.Increment.First
import AnomalousScaling.Ext.Increment.Main.Clock
import AnomalousScaling.Frozen.coarse_slope_mean
import AnomalousScaling.Frozen.induction_residue_fn
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Proof.Recurrence.Parameters
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth of the shifted increment structure function

AZ, `sections/14-increments.tex:277-280`: Lemma 14.13 applied to `𝒟` along every residue, for every
shift, with Proposition 14.18 as the only premise.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

/-- The displayed bound of AZ `14-increments.tex:278-280` for every shift, at every scale
`l = L₀ + g`, deduced from Proposition 14.18. -/
theorem incrementCellStructure_growth_of_recurrence (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (inc_recurrence :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → ∀ hJ₀ : J₀ = j + J + 1,
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ (γ p : ℝ) (hp : (γ, p) ∈ admissibleRange κ c γ₀),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    haveI := neZero_of_model M
    ∀ (r : ℝ) (n : ℤ) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)),
    ∀ (e e' : Vec d), Book.Ch02.vecNorm e = 1 → ∀ he' : Book.Ch02.vecNorm e' = 1,
    ∀ ϑ : cube (0 : Vec d) 0,
    let D := incrementCellStructure M n r hr ϑ e' he' p hp.2.2.1
    ∀ (res : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (hb : J₀ ≤ b),
    -- `x a = 𝒟(m_a)`
    let x := fun a : ℕ ↦
      D ⟨residueScale n (blockLength κ M.gamma) res a, residueScale_ge_base n _ res a⟩
    -- `𝓗_2(b − 1)` (carrier) and `𝓗^𝒟_2(b − 1)` (written out)
    AlmostMonotone M n e e' p κ res 2 (b - 1) →
    (∀ a a' : ℕ, a ≤ a' → a' ≤ b - 1 →
      0 < x a ∧ x a < ⊤ ∧ x a ≤ ENNReal.ofReal 2 * x a' ∧
        D ⟨n + 2, le_rfl⟩ ≤ ENNReal.ofReal 2 * x a') →
    let hs := residueScale_step (n := n) res (j := j) (b := b) (by omega)
    let DL := D ⟨residueScale n (blockLength κ M.gamma) res (b - 1), hs.1.trans hs.2.1⟩
    let DL' := D ⟨residueScale n (blockLength κ M.gamma) res (b - 1 - j), hs.1⟩
    x b < ⊤ ∧
    |(x b).toReal -
        Real.exp (growthExponent d p * tau M.nu γ cstar
          (residueScale n (blockLength κ M.gamma) res (b - 1)) (blockLength κ γ).toNat) *
          DL.toReal - p * meanSlope M hs * DL'.toReal| ≤ C * p ^ 2 * γ * DL.toReal) :
    ∃ c E : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 ≤ E ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ (γ p : ℝ) (hp : (γ, p) ∈ admissibleRange κ c γ₀),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (r : ℝ) (n : ℤ) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)),
    molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ (e e' : Vec d), Book.Ch02.vecNorm e = 1 → ∀ he' : Book.Ch02.vecNorm e' = 1,
    ∀ (ϑ : cube (0 : Vec d) 0) (g : ℕ),
      let D := incrementCellStructure M n r hr ϑ e' he' p hp.2.2.1 ⟨n + 2 + g, by omega⟩
      0 < D ∧ D < ⊤ ∧
      |Real.log D.toReal - growthExponent d p * tau M.nu γ cstar (n + 2) g| ≤
        E * p * Real.sqrt γ + E / blockLength κ γ * p ^ 2 * γ * g := by
  classical
  obtain ⟨Jf, hfirst⟩ := inc_first d hd cstar hcstar κ hκ
  obtain ⟨Jm, hmean⟩ := coarse_slope_mean d hd cstar hcstar κ hκ
  obtain ⟨Jr, hrec⟩ := inc_recurrence
  let J := max 1 (max Jf (max Jm Jr))
  let j := 2 * J + 2
  let J₀ := j + J + 1
  have hj : 4 ≤ j := by omega
  have hJ₀ : j + 2 ≤ J₀ := by omega
  obtain ⟨Cf, cf, hCf, hcf, hcf1, hfirst⟩ := hfirst J j J₀ (by omega) le_rfl rfl
  obtain ⟨Cm, δm, hδm, hmean⟩ := hmean J j J₀ (by omega) le_rfl rfl
  obtain ⟨Cr, cr, -, hcr, -, hrec⟩ := hrec J j J₀ (by omega) le_rfl rfl
  obtain ⟨δi, Ci, hδi, -, -, hinner⟩ := (inner_smallest_scale d hd cstar hcstar).2
  obtain ⟨ca, Ca, Ca', δa, hca, -, hCa, hCa', hδa, -, hmono⟩ :=
    Exports.structureFunction_almostMonotone_of_le_blockLength d hd cstar hcstar κ hκ
  let K := max (max Cf Cr) (max Cm Ci)
  have hKf : Cf ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKr : Cr ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKm : Cm ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKi : Ci ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 1 ≤ K := hCf.trans hKf
  have hK₀ : 0 < K := one_pos.trans_le hK
  obtain ⟨K', hind⟩ := induction_residue_fn d hd cstar hcstar κ hκ j J₀ hj hJ₀ K hK
  let B := max 1 K'
  have hB : 0 < B := one_pos.trans_le (le_max_left _ _)
  have hK'B : K' ≤ B := le_max_right _ _
  -- `c`, chosen before `Cmol`
  let c := min (min cf cr) (min (min ca (2 * Ca)⁻¹) (Real.sqrt B)⁻¹)
  have hc : 0 < c := lt_min (lt_min hcf hcr)
    (lt_min (lt_min hca (by positivity)) (inv_pos.mpr (Real.sqrt_pos.mpr hB)))
  have hccf : c ≤ cf := (min_le_left _ _).trans (min_le_left _ _)
  have hccr : c ≤ cr := (min_le_left _ _).trans (min_le_right _ _)
  have hcca : c ≤ ca := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcCa : c ≤ (2 * Ca)⁻¹ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcB : B * c ^ 2 ≤ 1 := by
    have hsq : c ^ 2 ≤ (Real.sqrt B)⁻¹ ^ 2 :=
      pow_le_pow_left₀ hc.le ((min_le_right _ _).trans (min_le_right _ _)) 2
    rw [inv_pow, Real.sq_sqrt hB.le] at hsq
    exact (mul_le_mul_of_nonneg_left hsq hB.le).trans_eq (mul_inv_cancel₀ hB.ne')
  have hc1 : c ≤ 1 := hccf.trans hcf1
  obtain ⟨δf, hδf, hδfmax, hfirst⟩ := hfirst c hc hccf
  obtain ⟨δr, hδr, -, hrec⟩ := hrec c hc hccr
  refine ⟨c, 2 * K + B, hc, hc1, by positivity, fun Cmol hCmol ↦ ?_⟩
  -- the thresholds, chosen after `Cmol`
  obtain ⟨δh, hδh, -, hthreshold⟩ :=
    Range.exists_block_length_threshold hκ.1 (max B Ca' * (1 + Cmol)) one_pos 9 one_pos
  refine ⟨min (min δf δr) (min (min δm δi) (min δa δh)),
    lt_min (lt_min hδf hδr) (lt_min (lt_min hδm hδi) (lt_min hδa hδh)),
    ((min_le_left _ _).trans (min_le_left _ _)).trans hδfmax, ?_⟩
  intro γ p hp M hM hR r n hr hmol e e' he he'
  obtain ⟨hγ, hγδ, hp2, hpmax⟩ := id hp
  simp only [le_min_iff] at hγδ
  obtain ⟨⟨hγf, hγr⟩, ⟨hγm, hγi⟩, hγa, hγh⟩ := hγδ
  have hγmax := hγf.trans hδfmax
  obtain ⟨hh, hh4, hrange, -, -, -⟩ :=
    Proof.recurrence_blockLength_range hκ.1 hc hc1 hδfmax ⟨hγ, hγf, hp2, hpmax⟩
  have hhR : ((blockLength κ γ : ℤ) : ℝ) = (blockLength κ γ).toNat := by exact_mod_cast hh.symm
  have hblock : 0 < blockLength κ γ := by omega
  have hh1 : (1 : ℝ) ≤ blockLength κ γ := by exact_mod_cast hblock
  obtain ⟨hbig, hnine⟩ := hthreshold γ hγ hγh _ hh
  rw [Real.rpow_one, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← hhR] at hnine
  rw [← hhR] at hbig hrange
  have hρ : 0 ≤ molecularRatio M.nu γ cstar (n + 2) := by
    have := hcstar.1
    unfold molecularRatio
    positivity
  have hbig' {a : ℝ} (ha : a ≤ max B Ca') :
      a * (1 + molecularRatio M.nu γ cstar (n + 2)) ≤ blockLength κ γ :=
    (mul_le_mul ha (by linarith only [hmol.trans (div_le_self hCmol hh1)]) (by positivity)
      (hB.le.trans (le_max_left _ _))).trans hbig
  have hsmall : K' * p ^ 2 * γ * blockLength κ γ ≤ 1 := calc
    _ ≤ B * p ^ 2 * γ * blockLength κ γ := by gcongr
    _ = B * (p ^ 2 * γ * blockLength κ γ) := by ring
    _ ≤ B * c ^ 2 := by gcongr
    _ ≤ 1 := hcB
  -- `𝓗₂` for `𝒮_p`, on every residue
  have hγM := hM.1
  subst γ
  let h := blockLength κ M.gamma
  have hexp : ENNReal.ofReal (Real.exp (Ca * p * Real.sqrt M.gamma)) ≤ ENNReal.ofReal 2 := by
    apply ENNReal.ofReal_le_ofReal
    have hsqrt : p * Real.sqrt M.gamma ≤ c := by
      apply le_of_sq_le_sq _ hc.le
      rw [mul_pow, Real.sq_sqrt hγ.le]
      exact (le_mul_of_one_le_right (by positivity) hh1).trans hrange
    have hhalf : Ca * p * Real.sqrt M.gamma ≤ Real.log 2 := calc
      _ = Ca * (p * Real.sqrt M.gamma) := by ring
      _ ≤ Ca * (2 * Ca)⁻¹ := by gcongr; exact hsqrt.trans hcCa
      _ = 1 / 2 := by field_simp
      _ ≤ _ := by linarith only [Real.log_two_gt_d9]
    exact (Real.exp_le_exp.mpr hhalf).trans_eq (Real.exp_log two_pos)
  obtain ⟨hSpos, hSmono⟩ := hmono M.gamma hγ hγa p hp2
    (hpmax.trans (by gcongr)) M hM hR n (hbig' (le_max_right _ _)) e e' he he'
  have hAM (res : Fin h.toNat) (b : ℕ) : AlmostMonotone M n e e' p κ res 2 b := by
    intro a a' haa' _
    have hs (a : ℕ) : n + 2 ≤ n + 2 + (res : ℕ) + a * blockLength κ M.gamma := by
      have : 0 ≤ (a : ℤ) * blockLength κ M.gamma := by positivity
      omega
    have hle : (a : ℤ) * blockLength κ M.gamma ≤ a' * blockLength κ M.gamma := by gcongr
    refine ⟨(hSpos _ (hs a)).1, (hSpos _ (hs a)).2, ?_, ?_⟩
    · exact (hSmono (n + 2 + (res : ℕ) + a' * blockLength κ M.gamma) _ (hs a)
        (by linarith only [hle]) (Or.inl ⟨(a' : ℤ) - a, by ring⟩)).trans (by gcongr)
    · exact (hSmono _ _ le_rfl (hs a') (Or.inr rfl)).trans (by gcongr)
  -- the means and the corrections of the residue scales
  have hstep (res : Fin h.toNat) (b : ℕ) (hb : J₀ ≤ b) :=
    residueScale_step (n := n) res (j := j) (b := b) (by omega)
  have hmean' (res : Fin h.toNat) (b : ℕ) (hb : J₀ ≤ b) :=
    hmean M.gamma hγ hγm hγmax M hM hR n res b hb _ _ _ rfl rfl rfl (hstep res b hb)
  have hβ (l : ℤ) : |betaAt M l| ≤ K * Real.sqrt M.gamma :=
    ((hinner M.gamma hγ hγi M hM hR).1.1 _).trans (by gcongr)
  intro ϑ g
  have hϑrec := hrec M.gamma p ⟨hγ, hγr, hp2, hpmax⟩ M hM hR r n hr e e' he he' ϑ
  obtain ⟨-, hstart, hbase, -⟩ :=
    (hfirst M.gamma p ⟨hγ, hγf, hp2, hpmax⟩ M hM hR r n hr e e' he he' ϑ).1
  have hup {x y : ℝ} (hx : x ≤ Cf * p * Real.sqrt M.gamma) (hy : y = K) :
      x ≤ y * p * Real.sqrt M.gamma := by subst hy; exact hx.trans (by gcongr)
  have hinit (g : ℕ) (hg : (g : ℤ) ≤ J₀ * blockLength κ M.gamma) :=
    And.intro (hstart g hg).1 (And.intro (hstart g hg).2.1 (hup (hstart g hg).2.2 rfl))
  have hres (res : Fin h.toNat) := by
    let μ (b : ℕ) : ℝ := if hb : J₀ ≤ b then meanSlope M (hstep res b hb) else 0
    refine hind M.gamma hγ hγmax M.nu M.nu_pos n (incrementCellStructure M n r hr ϑ e' he' p hp2)
      p hp2 res hnine hsmall (hbig' (hK'B.trans (le_max_left _ _))) hinit
      (fun a ↦ betaAt M (residueScale n h res a)) μ (fun a ↦ hβ _) (fun b hb ↦ ?_)
      (fun b hb ↦ ?_) (fun b hb H ↦ ?_)
    · simp only [μ, dite_eq_left hb]
      exact ((hmean' res b hb).2.2.1.trans (hmean' res b hb).2.2.2.1).trans (by gcongr)
    · have hb₁ : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
      have hb₂ : ((b - 1 - j : ℕ) : ℤ) = (b : ℤ) - 1 - j := by omega
      simp only [μ, dite_eq_left hb, hb₁, hb₂]
      exact (hmean' res b hb).2.2.2.2.trans (by gcongr)
    · obtain ⟨hfin, herr⟩ := hϑrec res b hb (hAM res (b - 1)) H
      simp only [μ, dite_eq_left hb]
      exact ⟨hfin, herr.trans (by gcongr)⟩
  have hKB : K' * p * Real.sqrt M.gamma ≤ B * p * Real.sqrt M.gamma := by gcongr
  have H := increment_log_sub_tau_le hcstar ⟨hγ, hγmax⟩ M.nu_pos (by positivity) hB.le hblock
    (incrementCellStructure M n r hr ϑ e' he' p hp2) (J₀ := J₀) (by omega) (hup hbase rfl) hinit
    (fun res ↦ ⟨fun b ↦ ⟨((hres res).1 b b b le_rfl le_rfl).1,
      ((hres res).1 b b b le_rfl le_rfl).2.1⟩, fun b hb ↦ ((hres res).2 b hb).trans (by
        have hb' : (0 : ℝ) ≤ b - J₀ + 1 := by
          have : (J₀ : ℝ) ≤ b := by exact_mod_cast hb
          linarith only [this]
        gcongr)⟩) g
  refine ⟨H.1, H.2.1, H.2.2.trans ?_⟩
  gcongr
  linarith only [hK₀]

end AnomalousScaling
