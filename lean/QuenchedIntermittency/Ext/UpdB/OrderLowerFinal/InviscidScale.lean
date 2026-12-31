module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import QuenchedIntermittency.Frozen.Defs.strainProfile
import IntermittentField.Exponents.Conventions.Limit
import IntermittentField.Inviscid.Limit.Dict
import QuenchedIntermittency.Ext.UpdB.Extended.InviscidMax
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.Viscous
import QuenchedIntermittency.Ext.UpdB.OrderTilt.BoundedGap
import QuenchedIntermittency.Zero.Limits.Lower

/-!
# The inequality between the scales at zero viscosity

Section 11, Step 6h(6) (`12-order.tex:402–403`). `exists_inviscid_scale_le` is the limit `ν ↓ 0` of
`exists_viscous_scale_le` for `s ≥ S₁`, together with the bounded gaps `s < S₁`, where the monotonicity in the
depth and `c_- ≤ 3^{-Ῡ S₁/2}` suffice.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency.OrderTilt
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerFinal

/-- The algebra of the limit. -/
private theorem limit_algebra {X Q β D p c₂ x y : ℝ} (hQ : 0 < Q) (hβ : 0 < β) (hD : 0 < D)
    (hp : 1 ≤ p) (hc₂ : 0 < c₂) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hXQ : c₂ ^ p * X * Q ≤ 4 * 2 ^ p * D ^ (p / 2) * β)
    (h : β * (D ^ (-p / 2) * x) ≤ Q * y + β * (1 / 2 * D ^ (-p / 2) * x)) :
    (c₂ / (16 * D)) ^ p * X * x ≤ y := by
  have h1 : β * (D ^ (-p / 2) * x) ≤ 2 * (Q * y) := by linarith only [h]
  have hDD : D ^ (p / 2) * D ^ (-p / 2) = 1 := by
    rw [← Real.rpow_add hD, show p / 2 + -p / 2 = 0 by ring, Real.rpow_zero]
  have hDp : D ^ p = D ^ (p / 2) * D ^ (p / 2) := by rw [← Real.rpow_add hD, add_halves]
  have h2 : (c₂ ^ p * X) * x * (Q * β) ≤ 8 * 2 ^ p * D ^ p * y * (Q * β) := by
    calc _ = (c₂ ^ p * X * Q) * (β * x) := by ring
      _ ≤ (4 * 2 ^ p * D ^ (p / 2) * β) * (β * x) := mul_le_mul_of_nonneg_right hXQ (by positivity)
      _ = 4 * 2 ^ p * D ^ p * β * (β * (D ^ (-p / 2) * x)) := by
          rw [hDp]
          linear_combination (-(4 * 2 ^ p * D ^ (p / 2) * β * β * x)) * hDD
      _ ≤ 4 * 2 ^ p * D ^ p * β * (2 * (Q * y)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_right h2 (by positivity)
  have h8 : (8 : ℝ) ≤ 8 ^ p := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num) hp
  have h16 : (16 * D) ^ p = 8 ^ p * 2 ^ p * D ^ p := by
    rw [show 16 * D = 8 * 2 * D by ring, Real.mul_rpow (by norm_num) hD.le,
      Real.mul_rpow (by norm_num) (by norm_num)]
  rw [Real.div_rpow hc₂.le (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity), h16]
  refine h3.trans ?_
  have : 8 * 2 ^ p * D ^ p * y ≤ 8 ^ p * 2 ^ p * D ^ p * y := by gcongr
  linarith only [this]

/-- **The inequality between the scales, for large `s`** (`12-order.tex:402`). -/
private theorem exists_large_gap (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {Λ₀ Λ₁ ε : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ₁) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 ∧ ∃ S₁ : ℤ, ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), γ ≤ γ₀ → IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ hρ : IsModelZeroShellLaw cstar (ShellField.zeroShellLaw M.P), ∀ K ∈ Set.Icc Λ₀ Λ₁,
      2 ≤ K / Real.sqrt γ → K / Real.sqrt γ ≤ γ ^ (-(3 / 4) : ℝ) → let p := K / Real.sqrt γ
      ∀ e' : Vec d, vecNorm e' = 1 →
      (∀ (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' p N hN < ⊤) →
      ∀ (Mi : ℤ) (hMi : 2 ≤ Mi) (s : ℤ), S₁ ≤ s → ∀ hs : s ≤ Mi - 2,
        ENNReal.ofReal (c₁ ^ p * (3 : ℝ) ^ ((1 - ε) *
            strainProfile cstar (ShellField.zeroShellLaw M.P) hρ K * s)) *
          inviscidStructureFn M e' p (Mi - s) (by omega) ≤ inviscidStructureFn M e' p Mi hMi := by
  obtain ⟨c₂, hc₂, hc₂1, S₁, γ₁, ϱ₀, hγ₁, hϱ₀, H⟩ :=
    exists_viscous_scale_le d hd cstar hcstar hΛ₀ hΛ hε hε₁
  obtain ⟨γ₂, hγ₂, hlim⟩ := exconv_limit_of_one_le d hd cstar hcstar
  obtain ⟨γ₃, hγ₃, hmax⟩ := order_tendsto_structureMax d hd cstar hcstar
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_neZero d
  have hd0 : 0 < (d : ℝ) := one_pos.trans_le hd1
  refine ⟨c₂ / (16 * d), by positivity, ?_, S₁, min γ₁ (min γ₂ γ₃), lt_min hγ₁ (lt_min hγ₂ hγ₃), ?_⟩
  · rw [div_le_one (by positivity)]; linarith only [hc₂1, hd1]
  intro γ M hγ hM hR hρ K hK hp2 hp3 p e' he' hfin Mi hMi s hs1 hs
  simp only [le_min_iff] at hγ
  obtain ⟨hg1, hg2, hg3⟩ := hγ
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨b, H⟩ := H (-s) (neg_le_neg hs1)
  obtain ⟨β, Q, hβ, hQ, hrel, H⟩ := H γ M hg1 hM hR hρ K hK hp2 hp3 (-Mi) (by omega) (by omega)
  have := ivlim_neBot
  have hp1 : 1 ≤ p := one_le_two.trans hp2
  have hx := hfin (Mi - s) (by omega)
  have hy := hfin Mi hMi
  have t1 := hlim γ hγ0 hg2 M hM hR e' he' p hp1 (-s) (-Mi) (by omega)
  rw [exexist_inv_congr M e' p (show -s - -Mi = Mi - s by ring) _ (by omega)] at t1
  have t2 := hlim γ hγ0 hg2 M hM hR e' he' p hp1 0 (-Mi) (by omega)
  rw [exexist_inv_congr M e' p (show 0 - -Mi = Mi by ring) _ hMi] at t2
  have t3 := hmax γ hγ0 hg3 M hM hR e' he' p hp2 (-Mi) (-s) (Mi - s).toNat (by omega) (by omega)
  rw [← exexistSeq_eq M e' p (N := Mi - s) (by omega) (by omega)] at t3
  have hle := le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal β)
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((d : ℝ) ^ (-p / 2))) t1 (.inr ENNReal.ofReal_ne_top))
      (.inr ENNReal.ofReal_ne_top))
    ((ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Q) t2 (.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal β)
        (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((d : ℝ) ^ (-p / 2))) t3
          (.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)))
        (.inr ENNReal.ofReal_ne_top)))
    (((Zero.qizero_tendsto_molecularRatio γ cstar b).eventually (ge_mem_nhds hϱ₀)).mono
      fun ν hν ↦ H ν hν e' he')
  generalize inviscidStructureFn M e' p (Mi - s) (by omega) = x at hx hle ⊢
  generalize inviscidStructureFn M e' p Mi hMi = y at hy hle ⊢
  lift x to NNReal using hx.ne
  lift y to NNReal using hy.ne
  rw [← ENNReal.ofReal_coe_nnreal (p := x), ← ENNReal.ofReal_coe_nnreal (p := y)] at hle ⊢
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (limit_algebra hQ hβ hd0 hp1 hc₂ x.2 y.2 ?_ hle)
  simpa using hrel

/-- **The inequality between the scales at zero viscosity** (`12-order.tex:402–403`). -/
theorem exists_inviscid_scale_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {Λ₀ Λ₁ ε : ℝ} (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ₁) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), γ ≤ γ₀ → IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ hρ : IsModelZeroShellLaw cstar (ShellField.zeroShellLaw M.P), ∀ K ∈ Set.Icc Λ₀ Λ₁,
      2 ≤ K / Real.sqrt γ → K / Real.sqrt γ ≤ γ ^ (-(3 / 4) : ℝ) → let p := K / Real.sqrt γ
      ∀ e' : Vec d, vecNorm e' = 1 →
      (∀ (N : ℤ) (hN : 2 ≤ N), inviscidStructureFn M e' p N hN < ⊤) →
      ∀ (Mi : ℤ) (hMi : 2 ≤ Mi) (s : ℤ), 0 ≤ s → ∀ hs : s ≤ Mi - 2,
        ENNReal.ofReal (c ^ p * (3 : ℝ) ^ ((1 - ε) *
            strainProfile cstar (ShellField.zeroShellLaw M.P) hρ K * s)) *
          inviscidStructureFn M e' p (Mi - s) (by omega) ≤ inviscidStructureFn M e' p Mi hMi := by
  obtain ⟨c₁, hc₁, hc₁1, S₁, γ₁, hγ₁, H⟩ := exists_large_gap d hd cstar hcstar hΛ₀ hΛ hε hε₁
  obtain ⟨γ₂, hγ₂, hmono⟩ := order_exexistSeq_monotone d hd cstar hcstar
  obtain ⟨C, hC, hprof⟩ := exists_profile_constants d cstar hcstar.1
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, C * Λ₁ ^ 2 / Real.log 3 * (max S₁ 0 : ℤ) = Y := ⟨_, rfl⟩
  have hS0 : (0 : ℝ) ≤ (max S₁ 0 : ℤ) := by exact_mod_cast le_max_right S₁ 0
  have hY0 : 0 ≤ Y := hY ▸ by positivity
  refine ⟨min c₁ (3 ^ (-Y / 2)), by positivity, (min_le_left ..).trans hc₁1, min γ₁ γ₂,
    lt_min hγ₁ hγ₂, ?_⟩
  intro γ M hγ hM hR hρ K hK hp2 hp3 p e' he' hfin Mi hMi s hs0 hs
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hp0 : 0 ≤ p := zero_le_two.trans hp2
  rcases le_or_gt S₁ s with hsS | hsS
  · refine le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      (H γ M (hγ.trans (min_le_left ..)) hM hR hρ K hK hp2 hp3 e' he' hfin Mi hMi s hsS hs)
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (min_le_left ..) hp0)
      (by positivity)
  obtain ⟨hl₀, hl₀L, -, -, -, -, hUp⟩ := hprof _ hρ Λ₀ Λ₁ hΛ₀ K hK
  have hΥ : 0 ≤ strainProfile cstar (ShellField.zeroShellLaw M.P) hρ K :=
    (pos_of_mul_pos_right (hl₀.trans_le hl₀L) hlog.le).le
  have hs0' : (0 : ℝ) ≤ s := by exact_mod_cast hs0
  have hsS' : (s : ℝ) ≤ (max S₁ 0 : ℤ) := by exact_mod_cast hsS.le.trans (le_max_left ..)
  have hexp : (1 - ε) * strainProfile cstar (ShellField.zeroShellLaw M.P) hρ K * s ≤ Y := by
    rw [← hY]
    refine mul_le_mul ?_ hsS' hs0' (by positivity)
    exact (mul_le_of_le_one_left hΥ (by linarith only [hε])).trans hUp
  have hcoef : min c₁ (3 ^ (-Y / 2)) ^ p * (3 : ℝ) ^ ((1 - ε) *
      strainProfile cstar (ShellField.zeroShellLaw M.P) hρ K * s) ≤ 1 := by
    calc _ ≤ ((3 : ℝ) ^ (-Y / 2)) ^ p * 3 ^ Y :=
          mul_le_mul (Real.rpow_le_rpow (by positivity) (min_le_right ..) hp0)
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity) (by positivity)
      _ = (3 : ℝ) ^ (-Y / 2 * p + Y) := by
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      _ ≤ 1 := by
          refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
          have := mul_le_mul_of_nonneg_left hp2 hY0
          change Y * 2 ≤ Y * p at this
          linarith only [this]
  refine (mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 hcoef)).trans ?_
  rw [exexistSeq_eq M e' p (n := (Mi - s).toNat) (by omega) (by omega),
    exexistSeq_eq M e' p (n := Mi.toNat) hMi (by omega)]
  exact hmono γ hγ0 (hγ.trans (min_le_right ..)) M hM hR e' he' p (one_le_two.trans hp2) (by omega)

end QuenchedIntermittency.OrderLowerFinal
