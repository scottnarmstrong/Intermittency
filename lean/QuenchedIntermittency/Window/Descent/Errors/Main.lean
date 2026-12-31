module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Paths
import AnomalousScaling.Common.Range.Arithmetic
import QuenchedIntermittency.Window.Descent.Errors.Columns
import QuenchedIntermittency.Window.Descent.Errors.Pointwise

/-! # The descent in one window: the errors are small (`04-window.tex`, Lemma 6.2 (a))

`ε_r = ℰ_{1/32}(x + □_r; a_l - (k_l - k_r)_{x + □_r}, σ̄_r)` is `AnomalousScaling.pathError` with no
marked scales (`T = ∅`), the identity rotation, scale `r` and cutoff `l`. With `l' = l - k_in`, the
sum of `ε_r` over `l' + 2 ≤ r ≤ l - 1` exceeds `ε` with probability at most `8 e^{-c h p}`.

The statement is uniform in the viscosity, so it needs neither `ϱ_{n+2} ≤ C_mol / h` nor
`l ≥ n + 2 + k_in` nor `x ∈ I_W`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Window

variable {d : ℕ}

/-- **Lemma 6.2 (a)** (`04-window.tex`): descent in one window, the errors along the descent are
small. Here `k_in = max{2, ⌈C₆ p / h⌉} h + 2` and
`ε_r = pathError M.nu (sigmaBar M) ∅ 1 ω x r l`. -/
theorem qidesA_prob_sum_pathError_gt_of_one_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (C₆ ε : ℝ)
    (hC₆ : 1 ≤ C₆) (hε : 0 < ε) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ c C γdes : ℝ, 0 < c ∧ 0 < C ∧ 0 < γdes ∧
    ∀ cflat : ℝ, 0 < cflat → cflat ≤ 1 →
    ∀ γ : ℝ, 0 < γ → γ ≤ γdes →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 1 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ (l : ℤ) (x : Vec d),
        let kin : ℤ := max 2 ⌈C₆ * p / blockLength κ γ⌉ * blockLength κ γ + 2
        M.P.toMeasure {ω | ε < ∑ r ∈ Finset.Icc (l - kin + 2) (l - 1),
            pathError M.nu (sigmaBar M) ∅ 1 ω x r l} ≤
          ENNReal.ofReal (C * Real.exp (-(c * blockLength κ γ * p))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Real.sqrt d) (show (1 : ℝ) < 3 by norm_num)
  set Cd := max 100 ((3 : ℝ) ^ N) with hCddef
  have hCd : 100 ≤ Cd := le_max_left ..
  obtain ⟨Ce, γ₁, hCe, hγ₁, hpt⟩ := qidesA_pathError_sq_le d hd cstar hcstar.1 Cd hCd
  obtain ⟨B, H, γ₂, hB, hH0, hγ₂, htail⟩ :=
    qidesA_prob_sum_count_gt d hd cstar hcstar.1 Cd hCd N (le_max_right ..) hN.le
  have hG : 0 < qidesA_geom := qidesA_geom_pos
  set G := qidesA_geom with hGdef
  have hCe0 : 0 < Ce := zero_lt_one.trans_le hCe
  have hC60 : 0 < C₆ := zero_lt_one.trans_le hC₆
  set εs := min 1 (ε ^ 2 / (4 * Ce)) with hεs
  have hεs0 : 0 < εs := lt_min one_pos (by positivity)
  set τ := ε / (2 * Ce) with hτ
  have hτ0 : 0 < τ := by positivity
  set c₁ := εs / (20 * Real.exp 1 * B * (3 * G + 1) * C₆ ^ 2) with hc₁def
  have hc₁ : 0 < c₁ := by positivity
  set c₂ := εs / (2 * Real.exp 1 * B * (3 * G + 1)) with hc₂def
  set δ₀ := min 1 ((τ / (10 + 5 * C₆)) ^ 2) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min one_pos (by positivity)
  obtain ⟨γt, hγt, hγt256, hth⟩ := Range.exists_block_length_threshold hκ.1
    (max (4 * H * c₂) (4 * (1 + G) / c₁)) (a := 1) one_pos 3 (c' := δ₀) hδ₀0
  refine ⟨c₁ / 2, 8, min γt (min γ₁ (min γ₂ (1 / (4 * H)))),
    by positivity, by norm_num,
    lt_min hγt (lt_min hγ₁ (lt_min hγ₂ (by positivity))), ?_⟩
  intro cflat hcf0 hcf1 γ hγ hγle M hM hR p hp2 hp l x kin
  simp only [le_min_iff] at hγle
  obtain ⟨hγγt, hγγ₁, hγγ₂, hγH⟩ := hγle
  have hMγ : M.gamma = γ := hM.1
  have hγ1 : γ ≤ 1 := (hγγt.trans hγt256).trans (by norm_num)
  -- the block length
  set h : ℕ := (blockLength κ γ).toNat with hhdef
  have hh : (h : ℤ) = ⌈κ * |Real.logb 3 γ|⌉ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hhZ : blockLength κ γ = (h : ℤ) := hh.symm
  have hhR : (blockLength κ γ : ℝ) = h := by rw [hhZ, Int.cast_natCast]
  obtain ⟨hhlarge, hsmall⟩ := hth γ hγ hγγt h hh
  rw [Real.rpow_one, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hsmall
  have h4 : (4 : ℝ) ≤ h := by
    exact_mod_cast Range.four_le_block_length hγ (hγγt.trans hγt256) hκ.1 hh
  have h0 : (0 : ℝ) < h := by linarith only [h4]
  have hlog : |Real.log γ| ≤ 2 * h :=
    (Range.abs_log_le_inv_mul_block_length hγ hγ1 hκ.1 hh).1.trans
      (Range.abs_log_le_inv_mul_block_length hγ hγ1 hκ.1 hh).2
  -- the length of the descent
  set K : ℤ := max 2 ⌈C₆ * p / blockLength κ γ⌉ * blockLength κ γ with hKdef
  have hkin : l - kin + 2 = l - K := by
    change l - (K + 2) + 2 = l - K
    ring
  have hKR : (K : ℝ) = max 2 (⌈C₆ * p / h⌉ : ℝ) * h := by
    rw [hKdef, hhR, hhZ]
    push_cast
    rfl
  have hK2h : 2 * (h : ℝ) ≤ K := by
    rw [hKR]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le
  have hKp : C₆ * p ≤ K := by
    rw [hKR]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h0.le)
    exact (div_le_iff₀ h0).1 (Int.le_ceil _)
  have hKle : (K : ℝ) ≤ 2 * h + C₆ * p := by
    have hceil := (Int.ceil_lt_add_one (C₆ * p / h)).le
    have hmul := mul_le_mul_of_nonneg_right hceil h0.le
    rw [add_mul, div_mul_cancel₀ _ h0.ne', one_mul] at hmul
    have hCp : 0 ≤ C₆ * p := by positivity
    rw [hKR, max_mul_of_nonneg _ _ h0.le]
    exact max_le (by linarith only [hCp]) (by linarith only [hmul, h0])
  have hK0 : (0 : ℝ) < K := by linarith only [hK2h, h0]
  have hK1 : (1 : ℝ) ≤ K := by linarith only [hK2h, h4]
  have hKz : 0 ≤ K := by exact_mod_cast hK0.le
  have hpK : p ≤ K := (le_mul_of_one_le_left (by linarith only [hp2]) hC₆).trans hKp
  -- the range of `p`
  have hγh : 0 < γ * h := mul_pos hγ h0
  have hpsq : p * Real.sqrt (γ * h) ≤ 1 := by
    rw [hhR, Real.rpow_neg hγh.le, ← Real.sqrt_eq_rpow] at hp
    have h' := hp.trans (mul_le_of_le_one_left (inv_nonneg.2 (Real.sqrt_nonneg _)) hcf1)
    have := mul_le_mul_of_nonneg_right h' (Real.sqrt_nonneg (γ * h))
    rwa [inv_mul_cancel₀ (Real.sqrt_pos.2 hγh).ne'] at this
  have hp2γh : p ^ 2 * (γ * h) ≤ 1 := by
    have h' := pow_le_one₀ (n := 2) (mul_nonneg (by linarith only [hp2]) (Real.sqrt_nonneg _)) hpsq
    rwa [mul_pow, Real.sq_sqrt hγh.le] at h'
  have hγh3 : γ * (h : ℝ) ^ 3 ≤ 1 := hsmall.trans (min_le_left _ _)
  set a : ℝ := γ * (1 + Real.log γ ^ 2) with hadef
  have ha0 : 0 ≤ a := by positivity
  -- the deterministic term
  have hKa : (K : ℝ) * a ≤ τ := by
    have hL : 1 + Real.log γ ^ 2 ≤ 5 * (h : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hlog 2
      rw [sq_abs] at this
      nlinarith only [this, h4]
    set δ := γ * (h : ℝ) ^ 3 with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hsq : Real.sqrt δ = Real.sqrt (γ * h) * h := by
      rw [hδ, show γ * (h : ℝ) ^ 3 = γ * h * (h : ℝ) ^ 2 by ring, Real.sqrt_mul hγh.le,
        Real.sqrt_sq h0.le]
    have hpγ : p * γ * (h : ℝ) ^ 2 ≤ Real.sqrt δ := by
      have e : p * γ * (h : ℝ) ^ 2 = (p * Real.sqrt (γ * h)) * Real.sqrt δ := by
        rw [hsq]
        linear_combination (-(p * h)) * Real.sq_sqrt hγh.le
      rw [e]
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hpsq
    have hδsq : δ ≤ Real.sqrt δ := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact mul_le_of_le_one_left hδ0 hγh3
    have hsqτ : Real.sqrt δ ≤ τ / (10 + 5 * C₆) := by
      rw [Real.sqrt_le_left (by positivity)]
      exact hsmall.trans (min_le_right _ _)
    calc (K : ℝ) * a ≤ (2 * h + C₆ * p) * (γ * (5 * (h : ℝ) ^ 2)) :=
          mul_le_mul hKle (mul_le_mul_of_nonneg_left hL hγ.le) ha0
            (add_nonneg (by positivity) (mul_nonneg hC60.le (by linarith only [hp2])))
      _ = 10 * δ + 5 * C₆ * (p * γ * (h : ℝ) ^ 2) := by rw [hδ]; ring
      _ ≤ 10 * Real.sqrt δ + 5 * C₆ * Real.sqrt δ := by gcongr
      _ = (10 + 5 * C₆) * Real.sqrt δ := by ring
      _ ≤ (10 + 5 * C₆) * (τ / (10 + 5 * C₆)) := mul_le_mul_of_nonneg_left hsqτ (by positivity)
      _ = τ := mul_div_cancel₀ _ (by positivity)
  have hK2 : γ * h * (K : ℝ) ^ 2 ≤ 10 * C₆ ^ 2 := by
    have hKsq : (K : ℝ) ^ 2 ≤ 8 * (h : ℝ) ^ 2 + 2 * C₆ ^ 2 * p ^ 2 := by
      have h' := pow_le_pow_left₀ hK0.le hKle 2
      nlinarith only [h', sq_nonneg (2 * (h : ℝ) - C₆ * p)]
    have h' := mul_le_mul_of_nonneg_left hKsq hγh.le
    have h'' := mul_le_mul_of_nonneg_left hp2γh (show 0 ≤ 2 * C₆ ^ 2 by positivity)
    have hC2 : 1 ≤ C₆ ^ 2 := one_le_pow₀ hC₆
    nlinarith only [h', h'', hγh3, hC2]
  -- the parameters of the tail bound
  set σ := B * γ with hσdef
  have hσ : 0 < σ := mul_pos hB hγ
  set T := εs / ((K : ℝ) * (3 * G + 1)) with hTdef
  have hT : 0 < T := by positivity
  set L := (2 * Real.exp 1 * σ)⁻¹ * T with hLdef
  have hLeq : L = εs / (2 * Real.exp 1 * B * (3 * G + 1) * (γ * K)) := by
    rw [hLdef, hσdef, hTdef]
    field_simp
  have hLlow : c₁ * h * K ≤ L := by
    have e : c₁ * h * K = εs * (h * K) / (20 * Real.exp 1 * B * (3 * G + 1) * C₆ ^ 2) := by
      rw [hc₁def]
      ring
    rw [e, hLeq, div_le_div_iff₀ (by positivity) (by positivity)]
    have h' := mul_le_mul_of_nonneg_left hK2
      (show 0 ≤ εs * (2 * Real.exp 1 * B * (3 * G + 1)) by positivity)
    linear_combination h'
  have hc₁h : 4 * (1 + G) ≤ c₁ * h := by
    rw [mul_comm c₁]
    exact (div_le_iff₀ hc₁).1 ((le_max_right _ _).trans hhlarge)
  have hLK : 4 * (1 + G) * K ≤ L := (mul_le_mul_of_nonneg_right hc₁h hK0.le).trans hLlow
  have hW : (K : ℝ) + 1 + 2 * G ≤ L / 2 := by
    nlinarith only [hLK, hK1, mul_le_mul_of_nonneg_left hK1 hG.le]
  have hL2 : 2 ≤ L := by linarith only [hW, hK1, hG]
  have h2L1 : 2 * L + 1 ≤ (2 * H * γ)⁻¹ := by
    set y := (2 * H * γ)⁻¹ with hy
    have hy2 : 2 ≤ y := by
      rw [hy, le_inv_comm₀ two_pos (by positivity)]
      have h' := mul_le_mul_of_nonneg_left hγH (show 0 ≤ 2 * H by positivity)
      refine h'.trans_eq ?_
      field_simp
      ring
    have h2L : 2 * L ≤ c₂ / (γ * h) := by
      have e : c₂ / (γ * h) = εs / (2 * Real.exp 1 * B * (3 * G + 1) * (γ * h)) := by
        rw [hc₂def, div_div]
      rw [hLeq, e, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      have h' := mul_le_mul_of_nonneg_left hK2h
        (show 0 ≤ εs * (2 * Real.exp 1 * B * (3 * G + 1) * γ) by positivity)
      linear_combination h'
    have hc₂y : c₂ / (γ * h) ≤ y / 2 := by
      have h' : 4 * H * c₂ ≤ h := (le_max_left _ _).trans hhlarge
      have e : y / 2 = (h / (4 * H)) / (γ * h) := by
        rw [hy]
        field_simp
        ring
      rw [e]
      refine div_le_div_of_nonneg_right ?_ hγh.le
      rw [le_div_iff₀ (by positivity)]
      linear_combination h'
    linarith only [h2L, hc₂y, hy2]
  -- off a small event the sum of the errors is small
  have htailγ := htail γ M hM hR hγγ₂ x l K (by exact_mod_cast hK1) T hT hW h2L1
  rw [show (3 * G + 1) * T = εs / K by rw [hTdef]; field_simp] at htailγ
  set Rs := Finset.Icc (l - K) (l - 1) with hRs
  -- off the bad events the sum of the errors is small
  have hsub : {ω | ε < ∑ r ∈ Finset.Icc (l - kin + 2) (l - 1),
      pathError M.nu (sigmaBar M) ∅ 1 ω x r l} ≤ᵐ[M.P.toMeasure]
      {ω | ENNReal.ofReal (εs / K) <
        ∑ r ∈ Rs, (countXi Cd M.nu (sigmaBar M) ∅ ω x r + countPsi γ ∅ ω x r)} := by
    filter_upwards [hpt γ M hM hγγ₁] with ω hω
    intro hev
    change ε < ∑ r ∈ Finset.Icc (l - kin + 2) (l - 1),
      pathError M.nu (sigmaBar M) ∅ 1 ω x r l at hev
    rw [hkin] at hev
    by_contra htot
    rw [not_lt] at htot
    refine not_lt_of_ge ?_ hev
    set X : ℤ → ℝ≥0∞ := fun r ↦ countXi Cd M.nu (sigmaBar M) ∅ ω x r with hXdef
    set P : ℤ → ℝ≥0∞ := fun r ↦ countPsi γ ∅ ω x r with hPdef
    change ∑ r ∈ Rs, (X r + P r) ≤ ENNReal.ofReal (εs / K) at htot
    have hεK : εs / K ≤ 1 := (div_le_one hK0).2 ((min_le_left _ _).trans hK1)
    have hone : ∀ r ∈ Rs, X r + P r ≤ 1 := fun r hr ↦
      (Finset.single_le_sum (f := fun r ↦ X r + P r) (fun _ _ ↦ zero_le) hr).trans
        (htot.trans (ENNReal.ofReal_le_one.2 hεK))
    have hXfin : ∀ r ∈ Rs, X r ≠ ∞ := fun r hr ↦
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans (hone r hr))
    have hPfin : ∀ r ∈ Rs, P r ≠ ∞ := fun r hr ↦
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans (hone r hr))
    have htotR : ∑ r ∈ Rs, ((X r).toReal + (P r).toReal) ≤ εs / K := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_trans (le_of_eq ?_) htot)
      rw [ENNReal.ofReal_sum_of_nonneg fun r _ ↦
        add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hXfin r hr), ENNReal.ofReal_toReal (hPfin r hr)]
    set e : ℤ → ℝ := fun r ↦ pathError M.nu (sigmaBar M) ∅ 1 ω x r l with hedef
    have he0 : ∀ r, 0 ≤ e r := fun r ↦ homogErrorS_nonneg (by norm_num) _ _ _ _ _
    have hesq : ∀ r ∈ Rs, e r ^ 2 ≤ Ce * ((X r).toReal + (P r).toReal + a ^ 2) := fun r hr ↦ by
      have hrl : r ≤ l := by
        have := (Finset.mem_Icc.1 hr).2
        omega
      exact hω ∅ x r l hrl (le_self_add.trans (hone r hr)) (le_add_self.trans (hone r hr))
    have hcard : (Rs.card : ℝ) = K := by
      have h' : (Rs.card : ℤ) = K := by
        rw [hRs, Int.card_Icc]
        omega
      exact_mod_cast h'
    have hsq : (∑ r ∈ Rs, e r) ^ 2 ≤ ε ^ 2 := by
      have h1 : ∑ r ∈ Rs, e r ^ 2 ≤ Ce * (εs / K + K * a ^ 2) := by
        refine (Finset.sum_le_sum hesq).trans ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
        exact mul_le_mul_of_nonneg_left (add_le_add_left htotR _) hCe0.le
      have h2 := (sq_sum_le_card_mul_sum_sq (s := Rs) (f := e)).trans
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
      rw [hcard] at h2
      have h3 : (K : ℝ) * (Ce * (εs / K + K * a ^ 2)) = Ce * εs + Ce * (K * a) ^ 2 := by
        field_simp
      have h4 : Ce * εs ≤ ε ^ 2 / 4 := by
        refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hCe0.le).trans_eq ?_
        field_simp
      have h5 : Ce * (K * a) ^ 2 ≤ ε ^ 2 / 4 := by
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hK0.le ha0) hKa 2)
          hCe0.le).trans ?_
        rw [hτ, show Ce * (ε / (2 * Ce)) ^ 2 = ε ^ 2 / 4 / Ce by field_simp; ring]
        exact div_le_self (by positivity) hCe
      linarith only [h2, h3, h4, h5, sq_nonneg ε]
    exact (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun r _ ↦ he0 r) hε.le two_ne_zero).1 hsq
  -- conclusion
  have hexp : Real.exp (-(L / 2)) ≤ Real.exp (-(c₁ / 2 * blockLength κ γ * p)) := by
    rw [hhR, Real.exp_le_exp, neg_le_neg_iff]
    have h' := (mul_le_mul_of_nonneg_left hpK (mul_nonneg hc₁.le h0.le)).trans hLlow
    linarith only [h']
  exact (measure_mono_ae hsub).trans (htailγ.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left hexp (by norm_num))))

/-- **Lemma 6.2 (a)** (`04-window.tex`): descent in one window, the errors along the descent are
small. Here `k_in = max{2, ⌈C₆ p / h⌉} h + 2` and
`ε_r = pathError M.nu (sigmaBar M) ∅ 1 ω x r l`. -/
theorem qidesA_prob_sum_pathError_gt (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (C₆ ε : ℝ)
    (hC₆ : 1 ≤ C₆) (hε : 0 < ε) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ c C γdes : ℝ, 0 < c ∧ 0 < C ∧ 0 < γdes ∧
    ∀ cflat : ℝ, 0 < cflat → cflat ≤ 1 →
    ∀ γ : ℝ, 0 < γ → γ ≤ γdes →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ (l : ℤ) (x : Vec d),
        let kin : ℤ := max 2 ⌈C₆ * p / blockLength κ γ⌉ * blockLength κ γ + 2
        M.P.toMeasure {ω | ε < ∑ r ∈ Finset.Icc (l - kin + 2) (l - 1),
            pathError M.nu (sigmaBar M) ∅ 1 ω x r l} ≤
          ENNReal.ofReal (C * Real.exp (-(c * blockLength κ γ * p))) := by
  obtain ⟨c, C, γdes, hc, hC, hγdes, H⟩ :=
    qidesA_prob_sum_pathError_gt_of_one_le d hd cstar hcstar κ hκ C₆ ε hC₆ hε
  refine ⟨c, C, γdes, hc, hC, hγdes, ?_⟩
  intro cflat hcf hcf₁ γ hγ hγle M hM hR p hp hpmax
  exact H cflat hcf hcf₁ γ hγ hγle M hM hR p (one_le_two.trans hp) hpmax

end QuenchedIntermittency.Window
