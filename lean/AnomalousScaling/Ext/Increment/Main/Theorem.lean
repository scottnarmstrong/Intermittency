module

public import AnomalousScaling.Ext.Increment.PointValues
public import AnomalousScaling.Frozen.Defs.incrementStructure
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.meanSlope
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.residueScale_ge_base
public import AnomalousScaling.Frozen.residueScale_step
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Ext.Increment.Main.Averages
import AnomalousScaling.Ext.Increment.Main.Growth
import AnomalousScaling.Ext.Increment.Vectors
import AnomalousScaling.Frozen.tau_properties
import AnomalousScaling.Proof.Recurrence.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1.5 from the recurrence for the increments

AZ, `sections/14-increments.tex:274-288` and `sections/01-introduction.tex:152-165`. The premise is
Proposition 14.18.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

/-- The cell scale `n = ⌈log₃ r⌉ + 1` of a separation. -/
private theorem exists_cell_scale {r : ℝ} (hr : 0 < r) :
    ∃ n : ℤ, (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1) := by
  obtain ⟨k, hk⟩ := exists_mem_Ioc_zpow hr (by norm_num : (1 : ℝ) < 3)
  exact ⟨k + 2, by simpa using hk.1, by convert hk.2 using 2; ring⟩

private theorem molecularRatio_le_of_separation {ν γ cstar r B : ℝ} (hcstar : 0 < cstar)
    (hγ : 0 < γ) (hr₀ : 0 < r) (hB : 0 ≤ B) {n : ℤ} (hr : r ≤ (3 : ℝ) ^ (n - 1))
    (h : ν ^ 2 * γ ≤ B * cstar * r ^ (2 * γ)) : molecularRatio ν γ cstar (n + 2) ≤ B := by
  have hr' : r ≤ (3 : ℝ) ^ (((n + 2 : ℤ) : ℝ)) := by
    rw [Real.rpow_intCast]
    exact hr.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hpow : r ^ (2 * γ) ≤ (3 : ℝ) ^ (2 * γ * ((n + 2 : ℤ) : ℝ)) := by
    rw [show (3 : ℝ) ^ (2 * γ * ((n + 2 : ℤ) : ℝ)) =
      ((3 : ℝ) ^ (((n + 2 : ℤ) : ℝ))) ^ (2 * γ) by
        rw [← Real.rpow_mul (by norm_num), mul_comm]]
    exact Real.rpow_le_rpow hr₀.le hr' (by positivity)
  rw [molecularRatio, div_le_iff₀ (by positivity)]
  calc
    _ ≤ B * cstar * r ^ (2 * γ) := h
    _ ≤ B * cstar * (3 : ℝ) ^ (2 * γ * ((n + 2 : ℤ) : ℝ)) := by gcongr
    _ = _ := by ring

/-- `log (3^m / r)` and the number `g` of scales above `L₀ = n + 2`. -/
private theorem log_separation_bounds {r : ℝ} (hr₀ : 0 < r) {n m : ℤ}
    (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) {g : ℕ} (hg : m = n + 2 + g) :
    g * Real.log 3 ≤ Real.log ((3 : ℝ) ^ m / r) ∧
      Real.log ((3 : ℝ) ^ m / r) ≤ g * Real.log 3 + 4 * Real.log 3 := by
  have h₁ := Real.log_lt_log (by positivity) hr.1
  have h₂ := Real.log_le_log hr₀ hr.2
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [Real.log_zpow] at h₁ h₂
  rw [Real.log_div (by positivity) hr₀.ne', Real.log_zpow, hg]
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith only [h₁, h₂, hlog]

/-- AZ Theorem 1.5 (increments), from Proposition 14.18 (the recurrence for the increments). -/
theorem increments_of_recurrence (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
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
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (p : ℝ) (hp : 2 ≤ p), p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, ∀ (e e' : Vec d) (he : Book.Ch02.vecNorm e = 1) (he' : Book.Ch02.vecNorm e' = 1),
    ∀ (r : ℝ) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5)),
    M.nu ^ 2 * γ ≤ Cmol / blockLength κ γ * cstar * r ^ (2 * γ) →
      haveI := neZero_of_model M
      let D := incrementStructure M e e' p m r he he' hp hr hrm
      (AEMeasurable (fun t : (ℤ → ShellField d) × Matrix.orthogonalGroup (Fin d) ℝ ↦
          ⨍⁻ x in rotCube t.2.1 0 (m - 2),
            ENNReal.ofReal (|TwoLevel.solutionFun (rotCube t.2.1 0 m) (rotCube_isDomain t.2.2 0 m)
                (coeffField M.nu m t.1)
                (coeffField_isUniformlyElliptic M.nu_pos m t.1 (rotCube_isDomain t.2.2 0 m).2.1) e 0
                (x + r • matVecMul t.2.1 e') -
              TwoLevel.solutionFun (rotCube t.2.1 0 m) (rotCube_isDomain t.2.2 0 m)
                (coeffField M.nu m t.1)
                (coeffField_isUniformlyElliptic M.nu_pos m t.1 (rotCube_isDomain t.2.2 0 m).2.1) e 0
                x| ^ p) ∂volume)
        (M.P.toMeasure.prod (haarO d)) ∧
        0 < D ∧ D < ⊤ ∧
        |Real.log D.toReal - growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r)| ≤
          C * p * Real.sqrt γ +
            C / blockLength κ γ * growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r)) ∧
      ∀ m₀ : ℤ, m₀ ≤ m → ∀ hrm₀ : r ≤ (3 : ℝ) ^ (m₀ - 5),
        Real.log ((3 : ℝ) ^ m₀ / r) ≤ 6 * Real.log 3 →
        let D₀ := incrementStructure M e e' p m₀ r he he' hp hr hrm₀
        |Real.log (D.toReal / D₀.toReal) -
            growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / (3 : ℝ) ^ m₀)| ≤
          C * p * Real.sqrt γ +
            C / blockLength κ γ * growthExponent d p * γ *
              Real.log ((3 : ℝ) ^ m / (3 : ℝ) ^ m₀) := by
  obtain ⟨Jv, hvec⟩ := inc_vectors d hd cstar hcstar κ hκ
  obtain ⟨Cv, cv, -, hcv, hcv1, hvec⟩ := hvec Jv (2 * Jv + 2) _ le_rfl le_rfl rfl
  obtain ⟨cg, E, hcg, hcg1, hE, hgrow⟩ :=
    incrementCellStructure_growth_of_recurrence d hd cstar hcstar κ hκ inc_recurrence
  let c := min cv cg
  have hc : 0 < c := lt_min hcv hcg
  have hc1 : c ≤ 1 := (min_le_left _ _).trans hcv1
  obtain ⟨δv, hδv, hδvmax, hvec⟩ := hvec c hc (min_le_left _ _)
  refine ⟨c, hc, hc1, fun Cmol hCmol ↦ ?_⟩
  obtain ⟨δg, hδg, -, hgrow⟩ := hgrow Cmol hCmol
  let P := 2 * ((d : ℝ) + 2)
  let C₂ := E + 2 + P * E + Cmol
  have hP : 0 ≤ P := by positivity
  have hC₂ : 1 ≤ C₂ := by
    have : 0 ≤ P * E := by positivity
    linarith only [this, hE, hCmol]
  have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hC₂C : C₂ ≤ (2 + 3 * Real.log 3) * C₂ :=
    le_mul_of_one_le_left (by positivity) (by linarith only [hlog])
  refine ⟨(2 + 3 * Real.log 3) * C₂, min δv δg, hC₂.trans hC₂C, lt_min hδv hδg,
    (min_le_left _ _).trans hδvmax, ?_⟩
  intro γ hγ hγδ p hp hpmax M hM hR m e e' he he' r hr hrm hmol
  have hrange : (γ, p) ∈ admissibleRange κ c δv := ⟨hγ, hγδ.trans (min_le_left _ _), hp, hpmax⟩
  have hγmax := hrange.2.1.trans hδvmax
  obtain ⟨hh, hh4, -, -, hpγ, -⟩ := Proof.recurrence_blockLength_range hκ.1 hc hc1 hδvmax hrange
  have hh1 : (1 : ℝ) ≤ blockLength κ γ := by exact_mod_cast (show 1 ≤ blockLength κ γ by omega)
  have hh₀ : (0 : ℝ) < blockLength κ γ := one_pos.trans_le hh1
  have hccg : c ≤ cg := min_le_right _ _
  have hrange' : (γ, p) ∈ admissibleRange κ cg δg :=
    ⟨hγ, hγδ.trans (min_le_right _ _), hp, hpmax.trans (by gcongr)⟩
  obtain ⟨n, hrn⟩ := exists_cell_scale hr
  have hρ := molecularRatio_le_of_separation hcstar.1 hγ hr (by positivity) hrn.2 hmol
  obtain ⟨hAlow, hAp, -⟩ := Range.growth_exponent_bounds hp (show (2 : ℝ) ≤ d by exact_mod_cast hd)
  change p ^ 2 / P ≤ growthExponent d p at hAlow
  change growthExponent d p ≤ p ^ 2 / 4 at hAp
  have hA : 0 ≤ growthExponent d p := le_trans (by positivity) hAlow
  have hpA : p ^ 2 ≤ P * growthExponent d p := by
    rwa [div_le_iff₀' (by positivity)] at hAlow
  have hvec := (hvec γ p hrange M hM hR r n hrn e e' he he').1
  have hϑ := hgrow γ p hrange' M hM hR r n hrn hρ e e' he he'
  -- the bound with `C₂`, at every cube
  have key (m : ℤ) (hrm : r ≤ (3 : ℝ) ^ (m - 5)) :
      ∃ hm : n + 2 ≤ m, 0 < incrementStructure M e e' p m r he he' hp hr hrm ∧
        incrementStructure M e e' p m r he he' hp hr hrm < ⊤ ∧
        |Real.log (incrementStructure M e e' p m r he he' hp hr hrm).toReal -
            growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r)| ≤
          C₂ * p * Real.sqrt γ +
            C₂ / blockLength κ γ * growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r) := by
    have hnm : n - 2 < m - 5 := (zpow_lt_zpow_iff_right₀ (by norm_num)).mp (hrn.1.trans_le hrm)
    obtain ⟨g, rfl⟩ : ∃ g : ℕ, m = n + 2 + g := ⟨(m - (n + 2)).toNat, by omega⟩
    refine ⟨by omega, ?_⟩
    have hint := (hvec ⟨n + 2 + g, by omega⟩).2.2
    have hτ := (tau_properties cstar hcstar γ ⟨hγ, hγmax⟩ M.nu M.nu_pos).2.2.1 (n + 2) g
    have H := abs_log_lintegral_sub_le (shiftMeasure_univ d) (ae_of_all _ fun ϑ ↦
      ⟨(hϑ ϑ g).1, (hϑ ϑ g).2.1, increment_clock_to_log (by positivity) hγ.le hpγ hh₀ hE hCmol hP hA
        hAp hpA (Nat.cast_nonneg g) (log_separation_bounds hr hrn rfl)
        ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩ hρ (hϑ ϑ g).2.2⟩)
    rw [hint] at H
    exact H
  obtain ⟨hm, hpos, hfin, hbound⟩ := key m hrm
  have hsep (m : ℤ) (hrm : r ≤ (3 : ℝ) ^ (m - 5)) : 0 ≤ Real.log ((3 : ℝ) ^ m / r) :=
    Real.log_nonneg ((one_le_div hr).mpr
      (hrm.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))))
  refine ⟨⟨(hvec ⟨m, hm⟩).1, hpos, hfin, hbound.trans ?_⟩, ?_⟩
  · have := hsep m hrm
    gcongr
  intro m₀ hm₀ hrm₀ hsmall D₀
  obtain ⟨-, hpos₀, hfin₀, hbound₀⟩ := key m₀ hrm₀
  have hℓ : Real.log ((3 : ℝ) ^ m / (3 : ℝ) ^ m₀) =
      Real.log ((3 : ℝ) ^ m / r) - Real.log ((3 : ℝ) ^ m₀ / r) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) hr.ne',
      Real.log_div (by positivity) hr.ne']
    ring
  rw [hℓ, Real.log_div (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
    (ENNReal.toReal_pos hpos₀.ne' hfin₀.ne).ne']
  refine increment_log_sub_of_two (by positivity) hγ.le hpγ hh1 (by positivity) hA hAp ?_
    ⟨hsep m₀ hrm₀, hsmall⟩ hbound hbound₀
  exact Real.log_le_log (by positivity) (by gcongr; norm_num)

end AnomalousScaling
