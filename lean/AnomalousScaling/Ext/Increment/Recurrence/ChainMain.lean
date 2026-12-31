module

public import AnomalousScaling.Ext.Increment.Recurrence.RemainderReadout
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.residueScale_ge_base
public import AnomalousScaling.Frozen.residueScale_step
import AnomalousScaling.Ext.Increment.Recurrence.Bounded
import AnomalousScaling.Ext.Increment.Recurrence.ChainAverage
import AnomalousScaling.Ext.Increment.Recurrence.ChainBase
import AnomalousScaling.Ext.Increment.Recurrence.ChainSlope
import AnomalousScaling.Ext.Increment.Recurrence.DecouplingWeights
import AnomalousScaling.Ext.Increment.Recurrence.ObservedChain
import AnomalousScaling.Ext.Second.Range
import AnomalousScaling.SecondOrder.Chain23.Geometry
import AnomalousScaling.SecondOrder.Chain23.Step
import AnomalousScaling.SecondOrder.Slopes.Data

/-!
# The first remainder of the increments

AZ, Theorem 3.14(a) for the increments, as used in Proposition 14.18, Step 2
(`sections/14-increments.tex:252-275`): Lemma 14.8 applies to the increment vectors `𝐡_{V_s(y), y}`
and gives the mixed moments of `|𝐫^v| + |Σ_i| |𝐡'_i|` against the grandchild vectors `𝐡'_i`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.SecondOrder
open AnomalousScaling.FirstOrder
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

private theorem chain_defect_constant {C K₁ K p γ : ℝ} (hC : 0 ≤ C) (hCK : C ≤ K₁)
    (hK : K₁ * K₁ ≤ K) (hp : 0 ≤ p) (hγ : 0 ≤ γ) :
    ENNReal.ofReal (C * p * γ) * ENNReal.ofReal K₁ ≤ ENNReal.ofReal (K * p * γ) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ = C * K₁ * (p * γ) := by ring
    _ ≤ K * (p * γ) := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hCK (hC.trans hCK)).trans hK) (mul_nonneg hp hγ)
    _ = _ := by ring

private theorem chain_crude_constant {C C' K₁ γ p : ℝ} {P P' : ℝ≥0∞} (hC : 0 ≤ C) (hCK : C ≤ K₁)
    (hC' : 0 ≤ C') (hCK' : C' ≤ K₁) (hK : 1 ≤ K₁) (hγ : 0 ≤ γ) (hp : 1 ≤ p) (hpγ : p * γ ≤ 1)
    (hP : P' ≤ 2 * P) :
    ENNReal.ofReal (2 ^ (p - 1)) * ((ENNReal.ofReal (C * p * γ) * ENNReal.ofReal K₁) ^ p * P' +
        ENNReal.ofReal ((K₁ * C' ^ 2 * Real.sqrt (p * γ)) ^ p) * P') ≤
      ENNReal.ofReal (4 * K₁ ^ (3 : ℕ) * Real.sqrt (p * γ)) ^ p * P := by
  have hp0 := zero_le_one.trans hp
  have hpγ0 := mul_nonneg hp0 hγ
  let x := K₁ ^ (3 : ℕ) * Real.sqrt (p * γ)
  have hx : 0 ≤ x := by positivity
  have hs : p * γ ≤ Real.sqrt (p * γ) := Real.le_sqrt_of_sq_le (by nlinarith only [hpγ, hpγ0])
  have h1 : (ENNReal.ofReal (C * p * γ) * ENNReal.ofReal K₁) ^ p ≤ ENNReal.ofReal x ^ p := by
    refine ENNReal.rpow_le_rpow ((chain_defect_constant hC hCK (K := K₁ ^ (3 : ℕ)) (by
      nlinarith only [mul_nonneg (mul_self_nonneg K₁) (sub_nonneg.2 hK)]) hp0 hγ).trans
      (ENNReal.ofReal_le_ofReal ?_)) hp0
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have h2 : ENNReal.ofReal ((K₁ * C' ^ 2 * Real.sqrt (p * γ)) ^ p) ≤ ENNReal.ofReal x ^ p := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))) hp0
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC' hCK' 2)
      (by linarith only [hK])).trans_eq (by ring)
  have h3 : ENNReal.ofReal (2 ^ (p - 1)) * 4 ≤ ENNReal.ofReal 4 ^ p := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) hp0, ← ENNReal.ofReal_ofNat 4,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : (4 : ℝ) ^ p = 2 ^ (2 * p) := by
      rw [Real.rpow_mul zero_le_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    rw [h4, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hp])
  calc
    _ ≤ ENNReal.ofReal (2 ^ (p - 1)) * (ENNReal.ofReal x ^ p * (2 * P) +
        ENNReal.ofReal x ^ p * (2 * P)) := by gcongr
    _ = (ENNReal.ofReal (2 ^ (p - 1)) * 4) * ENNReal.ofReal x ^ p * P := by ring
    _ ≤ ENNReal.ofReal 4 ^ p * ENNReal.ofReal x ^ p * P := by gcongr
    _ = _ := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0, ← ENNReal.ofReal_mul (by norm_num)]
        congr 3
        ring

/-- **Theorem 3.14(a) for the increments** (AZ, Proposition 14.18, Step 2): the mixed moments of the
first remainder `𝐫^v` and of the coarse slope against the grandchild increments, at a step of a
residue where `𝒟` is almost monotone. It is the instance of Lemma 14.8 for the vectors
`𝐡_{V_s(y), y}`. -/
theorem exists_increment_remV_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → ∀ hJ₀ : J₀ = j + J + 1,
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ (γ p : ℝ) (hp : (γ, p) ∈ admissibleRange κ c γ₀),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    haveI := neZero_of_model M
    ∀ (r : ℝ) (n : ℤ) (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)),
    ∀ (e e' : Vec d), vecNorm e = 1 → ∀ he' : vecNorm e' = 1,
    ∀ ϑ : cube (0 : Vec d) 0,
    let D := incrementCellStructure M n r hr ϑ e' he' p hp.2.2.1
    ∀ (res : Fin (blockLength κ M.gamma).toNat) (b : ℕ) (hb : J₀ ≤ b),
    let x := fun a : ℕ ↦
      D ⟨residueScale n (blockLength κ M.gamma) res a, residueScale_ge_base n _ res a⟩
    AlmostMonotone M n e e' p κ res 2 (b - 1) →
    (∀ a a' : ℕ, a ≤ a' → a' ≤ b - 1 →
      0 < x a ∧ x a < ⊤ ∧ x a ≤ ENNReal.ofReal 2 * x a' ∧
        D ⟨n + 2, le_rfl⟩ ≤ ENNReal.ofReal 2 * x a') →
    let hs := residueScale_step (n := n) res (j := j) (b := b) (by omega)
    ∀ q : ℝ, 2 ≤ q → q ≤ p →
      (∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
        Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
          vecNorm (incrementGrand M hs.1 i y ϑ hr he' ω) ^ (p - q) *
            (vecNorm (incrementRemV M hs i y ϑ hr he' ω) +
              matrixOperatorNorm (coarseSlope M hs i ω) *
                vecNorm (incrementGrand M hs.1 i y ϑ hr he' ω)) ^ q) ∂M.P.toMeasure) ≤
        ENNReal.ofReal ((C * Real.sqrt (q * γ)) ^ q) *
          D ⟨residueScale n (blockLength κ M.gamma) res (b - 1 - j), hs.1⟩ := by
  have : NeZero d := ⟨by omega⟩
  have hroot := incrementWeights_rootMoments hd hcstar hκ
  obtain ⟨JC, HC⟩ := so_chain_of_observed d hd hcstar hκ
  obtain ⟨JS, HS⟩ := exists_chain_slope_of_observed d hd hcstar hκ
  obtain ⟨JB, HB⟩ := exists_increment_chain_base d hd hcstar hκ
  obtain ⟨JW, HW⟩ := so_chain_weight_moments_of_order_eight d hd cstar κ hcstar hκ
  refine ⟨max 1 (max JC (max JS (max JB JW))), fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  simp only [max_le_iff] at hJ
  obtain ⟨hJ₁, hJC, hJS, hJB, hJW⟩ := hJ
  obtain ⟨CD, cD, hCD, hcD, HD⟩ := exists_increment_chain_defect_le d hd hcstar hκ J₀
    (j + 3 * J + 3) (by omega)
  obtain ⟨cS, hcS, HS⟩ := hroot.exists_of_eventually hd hcstar.1 (Nat.le_add_left 1 _)
    ((HS J j J₀ hJS hj hJ₀).mono fun _ H ↦ H Unit _)
  obtain ⟨CS, hCS, HS⟩ := HS ()
  obtain ⟨CB, cB, hCB, hcB, HB⟩ := HB J j J₀ hJB hj hJ₀
  obtain ⟨CW, cW, hCW, hcW, HW⟩ := HW J j J₀ hJW hj hJ₀
  obtain ⟨K₁, hKD, hKS, hKB, hKW⟩ : ∃ K, CD ≤ K ∧ CS ≤ K ∧ CB ≤ K ∧ CW ≤ K :=
    ⟨max CD (max CS (max CB CW)), by simp, by simp, by simp, by simp⟩
  have hK₁ : 1 ≤ K₁ := hCD.trans hKD
  let K := 4 * K₁ ^ (3 : ℕ)
  have hKK : K₁ * K₁ ≤ K := by
    have h := le_mul_of_one_le_right (mul_self_nonneg K₁) hK₁
    dsimp only [K]
    nlinarith only [h, hK₁]
  have hK : 1 ≤ K := (one_le_mul_of_one_le_of_one_le hK₁ hK₁).trans hKK
  obtain ⟨cC, hcC, HC⟩ := hroot.exists_of_eventually hd hcstar.1 (Nat.le_add_left 1 _)
    ((HC J j J₀ hJC hj hJ₀).mono fun _ H ↦ H Unit _)
  obtain ⟨C, hC, HC⟩ := HC () K hK
  let c₀ := min cD (min cS (min cB (min cW cC)))
  have hc₀ : c₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min hcD.1 (lt_min hcS.1 (lt_min hcB.1
    (lt_min hcW.1 hcC.1))), (min_le_left _ _).trans hcD.2⟩
  refine ⟨C, c₀, hC, hc₀.1, hc₀.2, fun c hc hcs ↦ ?_⟩
  have hc1 : c ≤ 1 := hcs.trans hc₀.2
  simp only [c₀, le_min_iff] at hcs
  obtain ⟨hcD', hcS', hcB', hcW', hcC'⟩ := hcs
  obtain ⟨gD, hgD, HD⟩ := HD c ⟨hc, hcD'⟩
  obtain ⟨gS, hgS, HS⟩ := HS c ⟨hc, hcS'⟩
  obtain ⟨gB, hgB, HB⟩ := HB c ⟨hc, hcB'⟩
  obtain ⟨gW, hgW, HW⟩ := HW c ⟨hc, hcW'⟩
  obtain ⟨gC, hgC, HC⟩ := HC c ⟨hc, hcC'⟩
  let γ₀ := min gD (min gS (min gB (min gW gC)))
  have hg₀ : γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256) := ⟨lt_min hgD.1 (lt_min hgS.1 (lt_min hgB.1
    (lt_min hgW.1 hgC.1))), (min_le_left _ _).trans hgD.2⟩
  refine ⟨γ₀, hg₀.1, hg₀.2, ?_⟩
  intro γ p hp M hM hrot r n hr e e' he he'
  obtain rfl : M.gamma = γ := hM.1
  have hgs := hp.2.1
  simp only [γ₀, le_min_iff] at hgs
  obtain ⟨hγD, hγS, hγB, hγW, hγC⟩ := hgs
  intro ϑ
  obtain ⟨hhalf, HB⟩ := HB ⟨hp.1, hγB, hp.2.2⟩ M hM hrot hr he he' ϑ
  intro 𝒟 res b hb x hH hmono hT q hq hqp
  simp only [ENNReal.ofReal_ofNat] at hmono
  have hp2 : 2 ≤ p := hp.2.2.1
  have hp1 : 1 ≤ p := one_le_two.trans hp2
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hγ : 0 < M.gamma := hp.1
  obtain ⟨hhγ, hh₄, -, hpγ, -⟩ := Second.orderRange_blockLength_range (a := 2) one_le_two
    hκ.1 hc hc1 hg₀.2 hp
  have hpγ1 : p * M.gamma ≤ 1 := by nlinarith only [hpγ, hp1, mul_nonneg hp0.le hγ.le]
  let h := (blockLength κ M.gamma).toNat
  have hh : (h : ℤ) = blockLength κ M.gamma := hhγ
  have hhpos : 0 < h := by omega
  set L' := residueScale n (blockLength κ M.gamma) res (b - 1 - j) with hL'
  set L := residueScale n (blockLength κ M.gamma) res (b - 1) with hL
  set m := residueScale n (blockLength κ M.gamma) res b with hm
  let w := (J : ℤ) * blockLength κ M.gamma
  let top := soTop n L' w
  let scale := soScale n L' L w
  obtain ⟨hw, hwL, (htop : 2 ≤ top), (hl : ∀ s, scale s ≤ scale (s + 1)),
    (hl₀ : ∀ s, n + 2 ≤ scale s), (hlL : ∀ s < top, scale s ≤ L')⟩ :=
    so_chain_scale_data (L := L) (B := blockLength κ M.gamma)
      (by omega) hJ₁ (by omega : J + j + 1 ≤ b) hL' hT.1 hT.2.1
  have hLm := hT.2.1.trans hT.2.2
  have hstop : scale top = L := soScale_top
  have hsm (s : ℕ) (hs : s < top) : scale (s + 1) ≤ m := by
    rcases Nat.lt_or_ge (s + 1) top with h | h
    · exact (hlL _ h).trans hLm
    · rw [show s + 1 = top by omega, hstop]
      exact hT.2.2
  obtain ⟨hU, hF⟩ := HW M.gamma p ⟨hγ, hγW, hp1, hp.2.2.2⟩ M hM hrot n e e' he he' res b hb hH
  have hU := hU m L L' hm hL hL' hT
  -- the values of `𝒟` at the scales of the chain
  let P (s : ℕ) := 𝒟 ⟨scale s, hl₀ s⟩
  have hD_eq {u v : ℤ} (huv : u = v) (hu : n + 2 ≤ u) (hv : n + 2 ≤ v) : 𝒟 ⟨u, hu⟩ = 𝒟 ⟨v, hv⟩ :=
    congrArg 𝒟 (Subtype.ext huv)
  have hres (s : ℕ) (hs : 1 ≤ s) (hst : s ≤ top) :
      ∃ a : ℕ, a ≤ b - 1 ∧ scale s = residueScale n (blockLength κ M.gamma) res a := by
    rcases hst.lt_or_eq with hst | rfl
    · have H := soScale_eq_residueScale (L := L) res.2 hJ₁ (by omega : J + j + 1 ≤ b)
        (show L' = residueScale n h res ((b : ℤ) - 1 - j) by rw [hh]) hs
        (show s < soTop n L' ((J : ℤ) * h) by rw [hh]; exact hst)
      rwa [show (((blockLength κ M.gamma).toNat : ℕ) : ℤ) = blockLength κ M.gamma from hh] at H
    · exact ⟨b - 1, le_rfl, hstop.trans (congrArg (residueScale n (blockLength κ M.gamma) res)
        (by omega : (b : ℤ) - 1 = ((b - 1 : ℕ) : ℤ)))⟩
  have hPm (s : ℕ) (hs : s < top) : P s ≤ 2 * P (s + 1) := by
    obtain ⟨a', ha', he'⟩ := hres (s + 1) (by omega) hs
    dsimp only [P]
    rw [hD_eq he' _ (residueScale_ge_base n _ res a')]
    rcases Nat.eq_zero_or_pos s with rfl | hs₀
    · exact (hmono a' a' le_rfl ha').2.2.2
    · obtain ⟨a, ha, he⟩ := hres s hs₀ hs.le
      rw [hD_eq he _ (residueScale_ge_base n _ res a)]
      refine (hmono a a' ?_ ha').2.2.1
      have hle := hl s
      rw [he, he', residueScale, residueScale] at hle
      exact_mod_cast le_of_mul_le_mul_right (show (a : ℤ) * blockLength κ M.gamma ≤
        a' * blockLength κ M.gamma by omega) (show 0 < blockLength κ M.gamma by omega)
  have hP (s : ℕ) (hs : s ≤ top) : 0 < P s ∧ P s < ⊤ := by
    refine ⟨?_, incrementCellStructure_lt_top hd M n hr ϑ he' hp2 _⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs₀
    · exact (ENNReal.ofReal_pos.2 (by norm_num)).trans_le hhalf
    · obtain ⟨a, ha, heq⟩ := hres s hs₀ hs
      exact (hmono a a le_rfl ha).1.trans_eq (hD_eq heq _ _).symm
  have hroot (s : ℕ) (hst : s < top) : ∃ r₀ : Fin h, ∃ a : ℕ,
      scale s = residueScale n (blockLength κ M.gamma) r₀ a ∧ 𝒟 ⟨n + 2, le_rfl⟩ ≤ 2 * P s ∧
        ∀ u : ℕ, u ≤ a → 𝒟 ⟨residueScale n (blockLength κ M.gamma) r₀ u,
          residueScale_ge_base n _ r₀ u⟩ ≤ 2 * P s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs₀
    · refine ⟨⟨0, hhpos⟩, 0, ?_, le_mul_of_one_le_left' one_le_two, fun u hu ↦ ?_⟩
      · simp only [scale, soScale_zero, residueScale, Nat.cast_zero, zero_mul, add_zero]
      · obtain rfl : u = 0 := by omega
        rw [hD_eq (by simp only [residueScale, Nat.cast_zero, zero_mul, add_zero]) _
          (le_refl (n + 2))]
        exact le_mul_of_one_le_left' one_le_two
    · obtain ⟨a, ha, heq⟩ := hres s hs₀ hst.le
      dsimp only [P]
      rw [hD_eq heq _ (residueScale_ge_base n _ res a)]
      exact ⟨res, a, heq, (hmono a a le_rfl ha).2.2.2, fun u hu ↦ (hmono u a hu ha).2.2.1⟩
  have hsc (s : ℕ) (hst : s + 2 ≤ top) :
      IsTwoScales n h J₀ (j + 3 * J + 3) 0 (scale s) (scale (s + 1)) (scale (s + 2)) := by
    obtain ⟨H, -, -⟩ := so_chain_scales (L := L) hhpos res.2 hJ₁ hj hJ₀ hb
      (show L' = residueScale n h res ((b : ℤ) - 1 - j) by rw [hh])
      (show L = residueScale n h res ((b : ℤ) - 1) by rw [hh])
      (show 2 ≤ s + 2 by omega) (show s + 2 ≤ soTop n L' ((J : ℤ) * h) by rw [hh]; exact hst)
    simp only [hh, Nat.add_sub_cancel] at H
    exact H
  have hvm (s : ℕ) (y : Fin d → ℤ) := incrementChain_measurable ϑ hr he' hd M (hl₀ s) y
  -- the vectors are observed
  have hobs (s : ℕ) (hs : s < top) (i : pairIndex d n (scale s) (scale (s + 1)) m) :
      ∃ (r₀ : Fin h) (a : ℕ), scale s = residueScale n (blockLength κ M.gamma) r₀ a ∧
        IsObservedFamily (incrementWeights d κ) M p n r₀ a (P s)
          fun y : pairCells d n (scale s) i.1 ↦ incrementChain M (hl₀ s) ϑ hr he' y.1 := by
    obtain ⟨r₀, a, hsa, h₁, h₂⟩ := hroot s hs
    refine ⟨r₀, a, hsa, ?_⟩
    have H := increment_isObservedFamily hd M hrot (hl₀ s) i.1 ϑ hr he' hp2 hsa hhalf h₁ h₂
    rwa [show (fun y : pairCells d n (scale s) i.1 ↦ incrementChain M (hl₀ s) ϑ hr he' y.1) = _ from
      funext fun y ↦ funext fun ω ↦
        (incrementGrand_eq_chain ϑ hr he' M ⟨hl₀ s, hl s, hsm s hs⟩ i y ω).symm]
  -- the defects and the crude bounds
  have hDef (s : ℕ) (hs : s + 2 ≤ top) (i : pairIndex d n (scale s) (scale (s + 1)) m)
      (X : (ℤ → ShellField d) → ℝ≥0∞) (hX : Measurable[sigmaGT M (scale s)] X) :
      ∫⁻ ω, X ω ^ p * ENNReal.ofReal (cellAvg _ fun y : pairCells d n (scale s) i.1 ↦
        vecNorm (incrementChainDefect M ⟨hl₀ s, hl s, hl (s + 1)⟩ ϑ hr he' y.1 ω) ^ p)
          ∂completedLaw M ≤ (ENNReal.ofReal (CD * p * M.gamma) *
            eLpNorm X (ENNReal.ofReal (4 * p)) (completedLaw M)) ^ p * P s := by
    obtain ⟨r₀, a, hsa, h₁, h₂⟩ := hroot s (by omega)
    exact HD ⟨hγ, hγD, hp.2.2⟩ M hM hrot n r₀ ϑ hr he' hhalf _ _ _ (hsc s hs) a hsa h₁ h₂ m i X hX
  have hFs (s : ℕ) (hs : s + 1 < top) (y : Fin d → ℤ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (8 * p)) :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t * matrixOperatorNorm (soFresh M (hl₀ s) (hl s) y ω)))
        ∂completedLaw M) ≤ ENNReal.ofReal K₁ :=
    (hF (hl₀ s) (hl s) (by have := (hsc s hs).1; omega)
      ((show scale (s + 1) - scale s ≤ _ from (hsc s hs).2.2.2.2.2.1).trans_eq (by rw [hh])) y t
        ht).trans (ENNReal.ofReal_le_ofReal hKW)
  have H := (HC ⟨hγ, hγC, hp.2.2⟩ M hM hrot n e e' he he' res b hb hH hm hL hL' hT hl₀ hl P
    (fun s ↦ incrementChain M (hl₀ s) ϑ hr he') hP hPm (fun s _ ↦ hvm s)
    (fun y ↦ (hvm top y).mono (sigmaLE_le_completedSigma M _ _) le_rfl) hobs
    (fun i q hq hqp ↦ (HB (hl 0)
      (by have := (hsc 0 htop).1; have h0 : scale 0 = n + 2 := rfl; omega)
      (by have h1 := (hsc 0 htop).2.2.2.2.2.1; have h0 : scale 0 = n + 2 := rfl
          rw [hh] at h1; omega) i.2.1 hK₁
      ((so_lintegral_le_completedLaw M _).trans (hFs 0 (by omega) i.2.1 (4 * p)
        ⟨by positivity, by linarith only [hp0]⟩)) q hq hqp).trans (mul_le_mul' (ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right hKB (by positivity)).trans hKK) (Real.sqrt_nonneg _)))
              (zero_le_one.trans hq)) le_rfl))
    (fun s hs₁ (hs : s + 1 < top) ↦ by
      obtain ⟨s, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      choose r₀ a hsa hη using hobs s (by omega)
      choose Z hZm hZs hZw using fun i ↦ HS ⟨hγ, hγS, hp.2.2⟩ M hM hrot n (r₀ i) (a i) (hsc s hs.le)
        (hsa i) (so_chain_previous_gap hw hwL (show 2 ≤ s + 2 by omega) hs.le) i
      have hZw (i) := hZw i (hP s (by omega)).1 (hP s (by omega)).2 (hη i)
      simp only [incrementChain_window_average ϑ hr he' M (hl₀ s) (hl s) p] at hZw
      exact (increment_chain_crude_average_le hd M hM hrot hT ⟨hl₀ s, hl s, hl (s + 1)⟩
        ((hlL (s + 1) (by omega)).trans hLm) ϑ hr he' hγ hp2 hK₁ hCS
        (fun y ↦ hFs (s + 1) hs y (8 * p) ⟨by positivity, le_rfl⟩) (hDef s hs.le)
        hZm hZs hZw).trans
          (chain_crude_constant (zero_le_one.trans hCD) hKD (zero_le_one.trans hCS) hKS hK₁ hγ.le
            hp1 hpγ1 (hPm s (by omega))))
    (fun s (hs : s + 2 ≤ top) ↦ (increment_chain_defect_average_le hd M hrot hT
      ⟨hl₀ s, hl s, hl (s + 1)⟩ ((hlL (s + 1) hs).trans hLm) (hlL s (by omega)) ϑ hr he'
        hp1 hK₁ top (s + 2)
      (fun i ↦ (hU i top (s + 2)).1)
      (fun i ↦ ((hU i top (s + 2)).2 (4 * p) ⟨by linarith only [hp1], by linarith only [hp0]⟩).trans
        (ENNReal.ofReal_le_ofReal hKW)) (hDef s hs)).trans (mul_le_mul' (ENNReal.rpow_le_rpow
          (chain_defect_constant (zero_le_one.trans hCD) hKD hKK hp0.le hγ.le) hp0.le) le_rfl))).2 q
    (one_le_two.trans hq) hqp
  -- the last step in the notation of the block
  have key : ∀ (l₁ l₂ : ℤ) (_ : l₁ = L') (_ : l₂ = L) (h₁ : n + 2 ≤ l₁) (h₂ : n + 2 ≤ l₂)
      (h₁₂ : l₁ ≤ l₂),
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
        Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hT i ω - 1)) *
          vecNorm (incrementChain M h₁ ϑ hr he' y.1 ω) ^ (p - q) *
          (vecNorm (matVecMul (matTranspose (1 + blockFresh M hT i ω))
              (incrementChain M h₂ ϑ hr he' y.1 ω - matVecMul (matTranspose
                (1 + soFresh M h₁ h₁₂ y.1 ω)) (incrementChain M h₁ ϑ hr he' y.1 ω))) +
            matrixOperatorNorm (coarseSlope M hT i ω) *
              vecNorm (incrementChain M h₁ ϑ hr he' y.1 ω)) ^ q) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt (q * M.gamma)) ^ q * 𝒟 ⟨l₁, h₁⟩ →
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun (i : pairIndex d n L' L m) y ↦
        Real.exp (2 * p * matrixOperatorNorm (laggedFactor M hT i ω - 1)) *
          vecNorm (incrementGrand M hT.1 i y ϑ hr he' ω) ^ (p - q) *
            (vecNorm (incrementRemV M hT i y ϑ hr he' ω) +
              matrixOperatorNorm (coarseSlope M hT i ω) *
                vecNorm (incrementGrand M hT.1 i y ϑ hr he' ω)) ^ q) ∂M.P.toMeasure ≤
        ENNReal.ofReal ((C * Real.sqrt (q * M.gamma)) ^ q) * 𝒟 ⟨L', hT.1⟩ := by
    rintro _ _ rfl rfl h₁ h₂ h₁₂ H
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    refine (lintegral_congr fun ω ↦ congrArg (fun f ↦ ENNReal.ofReal (pairCellAvg f))
      (funext fun i ↦ funext fun y ↦ ?_)).trans_le H
    simp only [incrementRemV, incrementGrand_eq_chain ϑ hr he' M hT, incrementChild_eq_chain]
    rw [so_top_of_vectors M hT y ω]
  refine key _ _ ?_ ?_ (hl₀ (top - 1)) (hl₀ (top - 1 + 1)) (hl (top - 1)) H.2
  · exact soScale_top_sub_one (L := L) hw hwL
  · rw [show top - 1 + 1 = top by omega]
    exact hstop

end AnomalousScaling
