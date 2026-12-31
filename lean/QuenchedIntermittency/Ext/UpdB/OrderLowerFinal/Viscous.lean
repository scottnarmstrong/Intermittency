module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.structureFunction
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.strainProfile
import IntermittentField.Exponents.Conventions.Real
import QuenchedIntermittency.Ext.UpdB.Extended.WindowMoments
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.EntropyBound
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.FactorSmall
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.PairEvent
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.ViscousMean

/-!
# The choice of the constants

Section 11, Step 6h(6) (`12-order.tex:402–403`). `exists_viscous_scale_le`: the inequality between the scales
`l` and `0` at small positive viscosity, with the constants in the order of the proof, and the bound of the
entropy (Step 6e).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root AnomalousScaling.Weighted
open IntermittentField QuenchedIntermittency.OrderLowerCopy QuenchedIntermittency.OrderLowerBlock
open QuenchedIntermittency.OrderTilt
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerFinal

private theorem exists_jd (x : ℝ) : ∃ jd N : ℕ, jd + 4 = 2 * N ∧ 1 ≤ jd ∧ x ≤ (3 : ℝ) ^ jd / 2 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * x) (show (1 : ℝ) < 3 by norm_num)
  refine ⟨2 * (m + 1), m + 3, by omega, by omega, ?_⟩
  have h : (3 : ℝ) ^ m ≤ 3 ^ (2 * (m + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [hm, h]

/-- The product of the constants of the slope and of the likelihood. -/
private theorem entropy_mul_le {X a Λ D p β' β₀ : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (h : X ≤ a ^ p * Real.exp (-(Λ + β'))) (hβ : Real.exp (-β') ≤ Real.exp (-β₀)) :
    X * ((2 / a) ^ p * Real.exp Λ * D) ≤ 4 * 2 ^ p * D * (1 / 4 * Real.exp (-β₀)) := by
  have h1 : (2 / a) ^ p * a ^ p = 2 ^ p := by
    rw [← Real.mul_rpow (by positivity) ha.le, div_mul_cancel₀ _ ha.ne']
  have h2 : Real.exp (-(Λ + β')) * Real.exp Λ = Real.exp (-β') := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ a ^ p * Real.exp (-(Λ + β')) * ((2 / a) ^ p * Real.exp Λ * D) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = ((2 / a) ^ p * a ^ p) * (Real.exp (-(Λ + β')) * Real.exp Λ) * D := by ring
    _ = 2 ^ p * D * Real.exp (-β') := by rw [h1, h2]; ring
    _ ≤ 2 ^ p * D * Real.exp (-β₀) := mul_le_mul_of_nonneg_left hβ (by positivity)
    _ = _ := by ring

/-- **The inequality at small viscosity** (`12-order.tex:402–403`). -/
theorem exists_viscous_scale_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {Λ₀ Λ₁ ε : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ₁) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ ≤ 1 ∧ ∃ S₁ : ℤ, ∃ γ₀ ϱ₀ : ℝ, 0 < γ₀ ∧ 0 < ϱ₀ ∧ ∀ l : ℤ, l ≤ -S₁ → ∃ b : ℤ,
      ∀ (γ : ℝ) (M : ABKModel d), γ ≤ γ₀ → IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ hρ : IsModelZeroShellLaw cstar (ShellField.zeroShellLaw M.P), ∀ K ∈ Set.Icc Λ₀ Λ₁,
      2 ≤ K / Real.sqrt γ → K / Real.sqrt γ ≤ γ ^ (-(3 / 4) : ℝ) →
      ∀ (n : ℤ) (hn : n + 2 ≤ l) (hn0 : n + 2 ≤ 0), let p := K / Real.sqrt γ
      ∃ β Q : ℝ, 0 < β ∧ 0 < Q ∧
        c₂ ^ p * (3 : ℝ) ^ ((1 - ε) * strainProfile cstar (ShellField.zeroShellLaw M.P) hρ K * (-(l : ℝ))) *
          Q ≤ 4 * 2 ^ p * (d : ℝ) ^ (p / 2) * β ∧
        ∀ ν : {v : ℝ // 0 < v}, molecularRatio ν.1 γ cstar b ≤ ϱ₀ → ∀ e' : Vec d, vecNorm e' = 1 →
        let M' : ABKModel d := { M with nu := ν.1, nu_pos := ν.2 }
        ENNReal.ofReal β * (ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) * structureFn M' e' p l n hn) ≤
          ENNReal.ofReal Q * structureFn M' e' p 0 n hn0 +
            ENNReal.ofReal β * (ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) *
              (Finset.Icc (n + 2) l).sup (structureFunction M' n e' e' p)) := by
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_neZero d)
  -- the constants of the root tree
  obtain ⟨C, Cδ, cT₀, hC, hCδ, hcT₀, hroot⟩ := exists_rootVariables d hd (cstar := cstar) hcstar
  obtain ⟨ε₀, δcnt, CX, hε₀, hδcnt, hCX, hTriple⟩ := exists_isRegularityTriple d hd hcstar.1
  obtain ⟨Ct, hCt, hroot⟩ := hroot (3 / 4) (by norm_num) (1 / 8) (by norm_num) (1 / 128) (by norm_num) CX
    hCX δcnt hδcnt ε₀ hε₀
  obtain ⟨cT, hcT0, hcT1, hcT2⟩ : ∃ cT : ℝ, 0 < cT ∧ cT ≤ cT₀ ∧ cT ≤ 1 :=
    ⟨min cT₀ 1, lt_min hcT₀ one_pos, min_le_left .., min_le_right ..⟩
  obtain ⟨γr, hγr, hroot⟩ := hroot Cδ le_rfl cT ⟨hcT0, hcT1⟩
  obtain ⟨jd, N, hN, hjd1, hjd⟩ := exists_jd (1 + (rhoC d + 4) * Real.sqrt d)
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧
      2 * κ * (C * 1) * (d : ℝ) ^ (3 / 2 : ℝ) ≤ 1 / (600 * d ^ 2) := by
    refine ⟨1 / (600 * d ^ 2) / (2 * C * (d : ℝ) ^ (3 / 2 : ℝ)), by positivity, le_of_eq ?_⟩
    field_simp
  -- the constants of the entropy
  obtain ⟨R, hR1, r₀, hent⟩ := exists_tilt_entropy d cstar hcstar.1 hΛ₀ hΛ hε hε₁
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, Real.log (1 + Real.log 3 / (2 * (d + 2)) * Λ₀ ^ 2) = l₀ := ⟨_, rfl⟩
  have hl₀0 : 0 < l₀ := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h : 0 < Real.log 3 / (2 * ((d : ℝ) + 2)) * Λ₀ ^ 2 := by positivity
    exact hl₀ ▸ Real.log_pos (by linarith only [h])
  simp only [hl₀] at hent
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hε'1 : ε / (8 * R) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hε₁, hR1]
  obtain ⟨r, hr, δ, hδ, hδm, act, outer, inner, hom, spacer, H, e₁, γe, ϱ₀, Cg, S₁, he₁, hγe, hϱ₀, hCg,
    hev⟩ := exists_pair_event d hd cstar hcstar hΛ₀ hΛ (ε' := ε / (8 * R)) (by positivity) hε'1 hCX hTriple
      (zero_le_one.trans hCδ) (s₀ := 1 / 128) (by norm_num) le_rfl hN hjd1 hjd hκ0 r₀
      (δch := ε * l₀ / 16) (δm := ε * l₀ / 48) (εd := ε / 8) (by positivity) (by positivity)
      (by positivity) (by linarith only [hε₁])
  obtain ⟨c₂, hc₂, hc₂1, hent⟩ := hent Cg hCg
  obtain ⟨γs, hγs, hsmall⟩ := exists_factor_small d hcstar.1 (CX := CX) (zero_le_one.trans hC)
    (zero_le_one.trans hCt) he₁ hκ0 hcT0.le hcT2 hκ
  obtain ⟨γh, hγh, hγh1, hblock⟩ := exconv_blockLength_threshold (show (2 / 3 : ℝ) < 3 / 4 by norm_num)
    (max H 0) one_pos
  refine ⟨c₂, hc₂, hc₂1, S₁, min (min γr γe) (min γs γh), ϱ₀,
    lt_min (lt_min hγr.1 hγe) (lt_min hγs hγh), hϱ₀, fun l hl ↦
    ⟨(copyBlocks act outer inner hom spacer jd l).cutoff 1, ?_⟩⟩
  intro γ M hγ hM hRot hρ K hK hp2 hp3 n hn hn0 p
  simp only [le_min_iff] at hγ
  obtain ⟨⟨hg1, hg2⟩, hg3, hg4⟩ := hγ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨hl1, hdens, hcard, hev⟩ := hev l hl
  obtain ⟨G, hG⟩ : ∃ G, copyBlocks act outer inner hom spacer jd l = G := ⟨_, rfl⟩
  rw [hG] at hdens hcard hev ⊢
  have hNt0 : 0 ≤ (G.count : ℝ) * act := hcard ▸ Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ -(l : ℝ) := by
    rw [neg_nonneg]
    exact_mod_cast (show l ≤ 0 by omega)
  have hs := hent _ hρ r hr K hK γ hγ0 hp2 δ hδ.le hδm (-(l : ℝ)) (G.count * act) hl0 hdens hNt0
  have ha0 : 0 < pairSlope M cstar (ε / (8 * R)) r K γ (G.count * act) := by
    unfold pairSlope; positivity
  refine ⟨1 / 4 * Real.exp (-(3 * δ * (-(l : ℝ) + Cg))), _, by positivity, ?_,
    entropy_mul_le ha0 (by positivity) hs le_rfl, ?_⟩
  · positivity
  intro ν hν e' he' M'
  have hM' : IsShellModel M' γ cstar := hM
  have hR' : IsRotationInvariant M' := hRot
  obtain ⟨hactive, hev⟩ := hev γ M' hg2 hM' hR' hν
  obtain ⟨hh1, -⟩ := hblock γ hγ0 hg4
  have hB0 : 0 ≤ blockLength (3 / 4) γ := by exact_mod_cast (le_max_right H 0).trans hh1
  obtain ⟨h, hh⟩ : ∃ h : ℕ, (h : ℤ) = blockLength (3 / 4) γ := ⟨_, Int.toNat_of_nonneg hB0⟩
  have hHh : H ≤ (h : ℝ) := by
    have h1 : ((h : ℤ) : ℝ) = blockLength (3 / 4) γ := by exact_mod_cast hh
    rw [Int.cast_natCast] at h1
    exact h1 ▸ (le_max_left H 0).trans hh1
  have hpγ : Real.sqrt (p * γ) ≤ γ ^ (1 / 8 : ℝ) :=
    order_sqrt_mul_le_rpow (δ := 1 / 4) hγ0 (hg4.trans (hγh1.trans (by norm_num)))
      (hp3.trans_eq (by norm_num)) (by norm_num)
  obtain ⟨Tm, hTm, Ψ, hΞ, h8, hcond⟩ := hroot γ ⟨hγ0, hg1⟩ p (one_le_two.trans hp2) hpγ M' hM' hR' h hh
    n l hn
  have hrs : 0 ≤ rStar cT cstar γ h := by unfold rStar; positivity
  obtain ⟨A, hA, hAL, hAE⟩ := hev h hHh Tm hTm.2.2.2 n hn _ hrs p (zero_lt_two.trans_le hp2) K hK
  obtain ⟨hprob, hpt⟩ := hAE _ hΞ (h8 jd hjd)
  have key := structureFn_le_of_pair_event hd hcstar M' hM' hR' (hg4.trans hγh1) hjd hn hl1 hp2 r hactive K
    (ε * l₀ / 16) e₁ hA hAL hΞ hcond (hsmall γ hγ0 hg3 h hh p hp2 hpγ) hprob hpt e' he'
  refine key.trans (add_le_add (le_of_eq ?_) le_rfl)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hcard]
  rfl

end QuenchedIntermittency.OrderLowerFinal
