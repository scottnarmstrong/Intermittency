module

public import LagrangianIntermittency.Ext.Floor.BadScales.Defs
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.latticePt
import LagrangianIntermittency.Ext.Floor.BadScales.Percolation
import LagrangianIntermittency.Ext.Floor.BadScales.Separated
import LagrangianIntermittency.Ext.Floor.BadScales.SiteTail
import LagrangianIntermittency.Ext.Floor.BadScales.LongShells
import LagrangianIntermittency.Invariance.Parameters.Asymptotics

/-! # Bad scales are rare

Lemma 9.4 of `sections/06-floor.tex:169–202`. The two bounds use the same calibration and cutoff
sample law as the other clauses of the `floorBounds` statement. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Support
open AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

noncomputable section

private theorem floorBad_small_window {Cfl δ b K : ℝ}
    (hδ : 0 < δ) (hb : 0 < b) (hK : 0 < K) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      Cfl * Real.sqrt γ * Real.rpow |Real.log γ| (7 / 2) ≤ δ ∧
      1 ≤ b * (Real.sqrt γ)⁻¹ ∧ K ≤ (γ * (1 + |Real.log γ|) ^ 6)⁻¹ := by
  have hacc : ∀ᶠ γ : ℝ in 𝓝[>] 0,
      Cfl * Real.sqrt γ * Real.rpow |Real.log γ| (7 / 2) ≤ δ := by
    have h := (Invariance.ltpar_tendsto_rpow_mul_log (a := 1 / 2) (b := 7 / 2)
      (by norm_num) (by norm_num)).const_mul Cfl
    rw [mul_zero] at h
    filter_upwards [h.eventually_le_const hδ] with γ hγ
    change Cfl * Real.sqrt γ * |Real.log γ| ^ (7 / 2 : ℝ) ≤ δ
    simpa only [Real.sqrt_eq_rpow, mul_assoc] using hγ
  have hsqrt : ∀ᶠ γ : ℝ in 𝓝[>] 0, Real.sqrt γ ≤ b := by
    simpa only [Real.sqrt_eq_rpow] using
      (Invariance.ltpar_tendsto_rpow_zero (a := 1 / 2) (by norm_num)).eventually_le_const hb
  have hlog := (Invariance.ltpar_tendsto_rpow_zero (a := 1 / 6) (by norm_num)).add
    (Invariance.ltpar_tendsto_rpow_mul_log (a := 1 / 6) (b := 1) (by norm_num) one_pos)
  rw [zero_add] at hlog
  have hpow := hlog.pow 6
  rw [zero_pow (by decide : (6 : ℕ) ≠ 0)] at hpow
  have hmul := hpow.eventually_le_const (inv_pos.2 hK)
  have hrate : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ * (1 + |Real.log γ|) ^ 6 ≤ K⁻¹ := by
    filter_upwards [self_mem_nhdsWithin, hmul] with γ (hγ : 0 < γ) h
    have he : (γ ^ (1 / 6 : ℝ) + γ ^ (1 / 6 : ℝ) * |Real.log γ| ^ (1 : ℝ)) ^ (6 : ℕ) =
        γ * (1 + |Real.log γ|) ^ 6 := by
      rw [Real.rpow_one, ← mul_one_add, mul_pow, ← Real.rpow_natCast (γ ^ (1 / 6 : ℝ)) 6,
        ← Real.rpow_mul hγ.le, show (1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    exact he ▸ h
  obtain ⟨γ₀, hg, hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hacc.and (hsqrt.and hrate))
  refine ⟨γ₀, hg, fun γ hp hγ ↦ ?_⟩
  obtain ⟨hfl, hs, hR⟩ := hh ⟨hp, hγ⟩
  refine ⟨hfl, ?_, ?_⟩
  · have hs' : (1 : ℝ) ≤ b / Real.sqrt γ :=
      (le_div_iff₀ (Real.sqrt_pos.2 hp)).2 (by simpa only [one_mul] using hs)
    simpa only [div_eq_mul_inv] using hs'
  · simpa only [inv_inv] using inv_anti₀ (by positivity : 0 < γ * (1 + |Real.log γ|) ^ 6) hR

private theorem floorBad_long_rate {γ : ℝ} (hγ : 0 < γ) (hsmall : γ ≤ 1 / 32)
    (a₀ δ₀ : ℝ) (r : ℕ) :
    (a₀ * δ₀) ^ 2 / 576 * (γ * (1 + |Real.log γ|) ^ 6)⁻¹ * (3 : ℝ) ^ r ≤
      (a₀ * δ₀ * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ ((1 - γ) * (r : ℝ)) / 2) ^ 2 / 144 := by
  have hpow : (3 : ℝ) ^ r ≤ ((3 : ℝ) ^ ((1 - γ) * (r : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast (3 : ℝ) r, ← Real.rpow_natCast ((3 : ℝ) ^ ((1 - γ) * (r : ℝ))) 2,
      ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (1 : ℝ) ≤ (1 - γ) * ((2 : ℕ) : ℝ) := by norm_num; linarith
    have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    linarith
  calc
    _ ≤ (a₀ * δ₀) ^ 2 / 576 * γ⁻¹ * (((3 : ℝ) ^ ((1 - γ) * (r : ℝ))) ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (floorBad_rate_le_inv hγ) (by positivity))
        hpow (by positivity) (by positivity)
    _ = _ := by
      simp only [div_pow, mul_pow, inv_pow, Real.sq_sqrt hγ.le]
      ring

/-- Lemma 9.4, with a lower calibration bound on the shared `Cgood` and an
intensity window chosen after the positive local tolerances. The conclusion
is the third conjunct of `floorBounds`. -/
theorem floor_badScales (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ Cmin : ℝ, 0 < Cmin ∧
    ∀ (Cgood γLocal a₀ δ₀ b₀ : ℝ), Cmin ≤ Cgood → 0 < γLocal → γLocal ≤ 1 / 32 →
      0 < a₀ → δ₀ ∈ Set.Ioc (0 : ℝ) (1 / 4) → 0 < b₀ →
    ∃ γ₂ cBad : ℝ, 0 < γ₂ ∧ γ₂ ≤ γLocal ∧ 0 < cBad ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γLocal →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    (γ ≤ γ₂ →
    (∀ k₀ : ℕ, 4 ≤ k₀ → Real.sqrt d < ((3 : ℝ) ^ (k₀ - 3) - 1) / 2 →
        ∀ (x : Vec d) (r : ℕ) (hr : 4 ≤ r),
    ∀ I : Finset ℤ, (∀ k ∈ I, ∀ k' ∈ I, k ≠ k' → (k₀ : ℤ) ≤ |k - k'|) →
      let L : ℝ := (3 : ℝ) ^ r
      let Mγ : ℝ := (γ * (1 + |Real.log γ|) ^ 6)⁻¹
      let locGood : ℤ → (Fin d → ℤ) → (Cutoff.CutoffSample d) → Prop := fun k v ω ↦
        ω ∈ goodCubeEvent M Cgood (k - r) (x + latticePt (k - r - 2) v) δ₀ ∧
          ∀ l : ℕ, l ≤ r →
            floorCharge M (k - r) (k - r + l) (by omega)
              (x + latticePt (k - r - 2) v) ω.1 ≤
              b₀ * δ₀ * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ (-(l : ℝ) / 8)
      let badN : ℤ → Set (Cutoff.CutoffSample d) := fun k ↦
        {ω | ∃ Γ : List (Fin d → ℤ), IsFloorCrossing r hr Γ ∧ Γ.Nodup ∧
          ({v | v ∈ Γ.tail ∧ locGood k v ω}.ncard : ℝ) < L / 2}
      let badX : ℤ → Set (Cutoff.CutoffSample d) := fun k ↦
        {ω | ENNReal.ofReal (a₀ * δ₀ * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ ((1 - γ) * (r : ℝ)) / 2) <
          ∑' j : {j : ℤ // k < j},
            ENNReal.ofReal ((3 : ℝ) ^ (-(((j : ℤ) - k : ℤ) : ℝ) / 2) * floorCharge M j.1 j.1 le_rfl x ω.1)}
      let EN := {ω | (I.card : ℝ) / 4 ≤ ({k | k ∈ I ∧ ω ∈ badN k}.ncard : ℝ)}
      let EX := {ω | (I.card : ℝ) / 4 ≤ ({k | k ∈ I ∧ ω ∈ badX k}.ncard : ℝ)}
      let μ := (Cutoff.cutoffSampleLaw M).toMeasure
      MeasurableSet EN ∧ MeasurableSet EX ∧
        μ EN + μ EX ≤ ENNReal.ofReal (2 * Real.exp (-(cBad * Mγ * L * I.card))))) := by
  obtain ⟨γ₁, Cmin, hγ₁, hCmin, hGood⟩ := floorBad_goodCube_tail d hd cstar hcstar.1
  obtain ⟨Bgate, rate, hBgate, hrate, hCross⟩ := floorBad_crossing_measure d hd
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (9 * (Real.sqrt d + 1)) (by norm_num : (1 : ℝ) < 3)
  refine ⟨Cmin, hCmin, ?_⟩
  intro Cgood γLocal a₀ δ₀ b₀ hCgood hγLocal hγMax ha₀ hδ₀ hb₀
  obtain ⟨Cfl, cG, _, hcG, hG⟩ := hGood Cgood hCgood
  let a := min (cG * δ₀ ^ 2 / 2) ((b₀ * δ₀) ^ 2 / 2)
  let Q : ℝ := (3 : ℝ) ^ ((5 / 4 : ℝ) * (q : ℝ))
  let D := rate * (a / Q)
  let F := (a₀ * δ₀) ^ 2 / 576
  have hδ := hδ₀.1
  have ha : 0 < a := by dsimp only [a]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hF : 0 < F := by dsimp only [F]; positivity
  let K := 1 + Real.log 3 / a + (max 1 Bgate) ^ 2 * Q / a + 8 * Real.log 2 / D +
    (5 / 2) * Real.log 2 / F
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨γ₀, hγ₀, hwin⟩ := floorBad_small_window (Cfl := Cfl) (K := K) hδ (mul_pos hb₀ hδ) hK
  refine ⟨min γ₀ (min γ₁ γLocal), min (D / 8) (F / 2), by positivity,
    (min_le_right _ _).trans (min_le_right _ _), by positivity, ?_⟩
  intro γ hγ hγL M hM _ hγ₂ k₀ hk₀ hgap x r hr I hsep L Mγ locGood badN badX EN EX μ
  have hγsmall : γ ≤ 1 / 32 := hγL.trans hγMax
  obtain ⟨hfl, hθ, hKM⟩ := hwin γ hγ (hγ₂.trans (min_le_left _ _))
  change K ≤ Mγ at hKM
  have hMγ : 0 < Mγ := by dsimp only [Mγ]; positivity
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hK₁ : 0 ≤ Real.log 3 / a := by positivity
  have hK₂ : 0 ≤ (max 1 Bgate) ^ 2 * Q / a := by positivity
  have hK₃ : 0 ≤ 8 * Real.log 2 / D := by positivity
  have hK₄ : 0 ≤ (5 / 2) * Real.log 2 / F := by positivity
  have hlog : Real.log 3 ≤ a * Mγ := by
    rw [mul_comm a Mγ, ← div_le_iff₀ ha]
    dsimp only [K] at hKM
    linarith only [hKM, hK₂, hK₃, hK₄]
  have hgate : (max 1 Bgate) ^ 2 ≤ a * Mγ / Q := by
    rw [le_div_iff₀ hQ, mul_comm a Mγ, ← div_le_iff₀ ha]
    dsimp only [K] at hKM
    linarith only [hKM, hK₁, hK₃, hK₄]
  have habsN : 8 * Real.log 2 ≤ D * Mγ := by
    rw [mul_comm D Mγ, ← div_le_iff₀ hD]
    dsimp only [K] at hKM
    linarith only [hKM, hK₁, hK₂, hK₄]
  have habsX : (5 / 2) * Real.log 2 ≤ F * Mγ := by
    rw [mul_comm F Mγ, ← div_le_iff₀ hF]
    dsimp only [K] at hKM
    linarith only [hKM, hK₁, hK₂, hK₃]
  let T := Real.sqrt (a * Mγ / Q)
  have hT : (max 1 Bgate) ≤ T := (Real.le_sqrt (by positivity) (by positivity)).2 hgate
  have hTsq : T ^ 2 = a * Mγ / Q := Real.sq_sqrt (by positivity)
  have htail (k : ℤ) (l : ℕ) (v : Fin d → ℤ) :
      μ.real (floorBad_site M Cgood δ₀ b₀ γ (k - r) r (x + latticePt (k - r - 2) v) l) ≤
        Real.exp (-(T ^ 2 * (3 : ℝ) ^ ((5 / 4 : ℝ) * ((l + q : ℕ) : ℝ)))) := by
    have hμ := hG M hM.2.1 (hM.1.trans_le
      (hγ₂.trans ((min_le_right _ _).trans (min_le_left _ _)))) δ₀
      ⟨by simpa only [hM.1] using hfl, hδ₀.2⟩ (k - r) (x + latticePt (k - r - 2) v)
    rw [hM.1] at hμ
    have haG : 2 * a ≤ cG * δ₀ ^ 2 := by
      have := min_le_left (cG * δ₀ ^ 2 / 2) ((b₀ * δ₀) ^ 2 / 2)
      linarith only [this]
    have haD : 2 * a ≤ (b₀ * δ₀) ^ 2 := by
      have := min_le_right (cG * δ₀ ^ 2 / 2) ((b₀ * δ₀) ^ 2 / 2)
      linarith only [this]
    have hμ' := hμ.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right haG hMγ.le))) (by norm_num))
    have h := floorBad_site_measure M Cgood b₀ δ₀ γ a hγ hM.1 hγsmall hθ ha haD (k - r) r
      (x + latticePt (k - r - 2) v) l hlog hμ'
    refine h.trans_eq ?_
    congr 2
    rw [hTsq, Nat.cast_add, mul_add, Real.rpow_add (by norm_num)]
    change a * Mγ * (3 : ℝ) ^ ((5 / 4 : ℝ) * l) =
      a * Mγ / Q * ((3 : ℝ) ^ ((5 / 4 : ℝ) * l) * Q)
    field_simp
  have hLoc (k : ℤ) (v : Fin d → ℤ) (ω : Cutoff.CutoffSample d) :
      locGood k v ω ↔ ω ∉ (⋃ l, floorBad_site M Cgood δ₀ b₀ γ (k - r) r
        (x + latticePt (k - r - 2) v) l) :=
    (floorBad_notMem_badSet M Cgood δ₀ b₀ γ (k - r) r (x + latticePt (k - r - 2) v) ω).symm
  have hN (k : ℤ) : μ (badN k) ≤ ENNReal.ofReal (Real.exp (-(D * Mγ * L))) := by
    have h := hCross q hq.le T ((le_max_left _ _).trans hT) ((le_max_right _ _).trans hT)
      M Cgood δ₀ b₀ γ x k r hr (htail k)
    have hRate : rate * T ^ 2 * (3 : ℝ) ^ r = D * Mγ * L := by
      rw [hTsq]
      dsimp only [L, D]
      ring
    rw [hRate] at h
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (Real.exp_pos _).le).2
      (by simpa only [badN, hLoc, μ, L, measureReal_def] using h)
  have hEN := floorBad_truncated_count M Cgood δ₀ b₀ γ k₀ hk₀ hgap x r hr I hsep
    (D * Mγ * L) (by positivity) (fun k _ ↦ by
      simpa only [badN, hLoc, Set.mem_compl_iff] using hN k)
  let s := a₀ * δ₀ * (Real.sqrt γ)⁻¹ * (3 : ℝ) ^ ((1 - γ) * (r : ℝ)) / 2
  have hLong : F * Mγ * L ≤ s ^ 2 / 144 := floorBad_long_rate hγ hγsmall a₀ δ₀ r
  have hDx : F * Mγ ≤ F * Mγ * L := le_mul_of_one_le_right (by positivity) hL
  have hDn : D * Mγ ≤ D * Mγ * L := le_mul_of_one_le_right (by positivity) hL
  have hEX := floorBad_long_count M x I s (by positivity)
    (by linarith only [hLong, hDx, habsX, Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  have hEN' : MeasurableSet EN ∧ μ EN ≤
      ENNReal.ofReal (Real.exp (-(D * Mγ * L / 4 - Real.log 2) * I.card)) := by
    simpa only [EN, badN, hLoc, Set.mem_compl_iff] using hEN
  refine ⟨hEN'.1, hEX.1, ?_⟩
  have hR₁ : min (D / 8) (F / 2) * Mγ * L ≤ D * Mγ * L / 4 - Real.log 2 := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left (D / 8) (F / 2)) hMγ.le)
      (zero_le_one.trans hL)
    linarith only [hm, habsN, hDn]
  have hR₂ : min (D / 8) (F / 2) * Mγ * L ≤ s ^ 2 / 144 - (5 / 4) * Real.log 2 := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right (D / 8) (F / 2)) hMγ.le)
      (zero_le_one.trans hL)
    linarith only [hm, habsX, hDx, hLong]
  let R := min (D / 8) (F / 2) * Mγ * L
  have hboundN : μ EN ≤ ENNReal.ofReal (Real.exp (-(R * I.card))) :=
    hEN'.2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (by rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right hR₁ (by positivity)))))
  have hboundX : μ EX ≤ ENNReal.ofReal (Real.exp (-(R * I.card))) :=
    hEX.2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (by rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_right hR₂ (by positivity)))))
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-(R * I.card))) + ENNReal.ofReal (Real.exp (-(R * I.card))) :=
      add_le_add hboundN hboundX
    _ = _ := by
      change _ = ENNReal.ofReal (2 * Real.exp (-(R * I.card)))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

end

end LagrangianIntermittency
