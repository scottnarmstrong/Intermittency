module

public import IntermittentField.Ext.IncRate.Readout
import IntermittentField.Exponents.Conventions.Real
import IntermittentField.Frozen.structureFn_eq_structureFunction
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Exports.AlmostMonotone
import AnomalousScaling.Frozen.tau_properties
import AnomalousScaling.Proof.Recurrence.Parameters

/-!
# Viscous block mixing

Choose the block length to absorb the weighted remainder into the main
term. The hypothesis on the molecular ratio is used only for the clock
and almost monotonicity and holds eventually as viscosity decreases.
Source: *The intermittent field*, 08-exponents.tex:402–422.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Proof
open scoped ENNReal

namespace IntermittentField

private theorem incrate_final_residue {n h : ℤ} (hh : 0 < h) {j J₀ : ℕ}
    (hj : j + 1 ≤ J₀) (hN : ((J₀ : ℤ) + 1) * h + 2 ≤ -n) :
    ∃ (r : Fin h.toNat) (b : ℕ), J₀ ≤ b ∧
      0 = residueScale n h r b ∧
      -h = residueScale n h r (b - 1) ∧
      -((j : ℤ) + 1) * h = residueScale n h r (b - 1 - j) ∧
      n + 2 ≤ -((j : ℤ) + 1) * h := by
  let k := -n - 2
  have hk : 0 ≤ k := by
    have := mul_nonneg (show 0 ≤ (J₀ : ℤ) + 1 by positivity) hh.le
    dsimp [k]
    omega
  have hb₀ : (J₀ : ℤ) + 1 ≤ k / h := (Int.le_ediv_iff_mul_le hh).2 (by dsimp [k]; omega)
  have hr₀ := Int.emod_nonneg k hh.ne'
  have hrh := Int.emod_lt_of_pos k hh
  let r : Fin h.toNat := ⟨(k % h).toNat, by omega⟩
  let b := (k / h).toNat
  have hr : ((r : ℕ) : ℤ) = k % h := Int.toNat_of_nonneg hr₀
  have hb : (b : ℤ) = k / h := Int.toNat_of_nonneg (by omega)
  have hk' : (k % h) + (k / h) * h = k := by
    exact Int.emod_add_ediv_mul k h
  have hbase : n + 2 + (r : ℕ) + (b : ℤ) * h = 0 := by
    rw [hr, hb]
    dsimp [k] at *
    omega
  refine ⟨r, b, by omega, hbase.symm, ?_, ?_, ?_⟩
  · rw [residueScale]
    linarith only [hbase, show ((b : ℤ) - 1) * h = (b : ℤ) * h - h by ring]
  · rw [residueScale]
    linarith only [hbase, show ((b : ℤ) - 1 - j) * h =
      (b : ℤ) * h + -((j : ℤ) + 1) * h by ring]
  · have := mul_le_mul_of_nonneg_right (show (j : ℤ) + 1 ≤ (J₀ : ℤ) + 1 by omega) hh.le
    linarith only [this, hN, show -((j : ℤ) + 1) * h = -(((j : ℤ) + 1) * h) by ring]

private theorem incrate_viscous_clock (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    {γ ν : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 256) (hν : 0 < ν)
    {L : ℤ} {h : ℕ} (hmol : molecularRatio ν γ cstar L ≤ 1)
    (hsmall : γ * h ≤ (Real.log 3)⁻¹) :
    Real.log 3 / 2 * γ * h ≤ tau ν γ cstar L h ∧ tau ν γ cstar L h ≤ 1 := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hρ : 0 ≤ molecularRatio ν γ cstar L := by
    have hc₀ := hcstar.1
    have hγ₀ := hγ.1
    unfold molecularRatio
    positivity
  obtain ⟨hlo, hhi⟩ := (tau_properties cstar hcstar γ hγ ν hν).2.1 L h
  constructor
  · refine (le_div_iff₀ (by linarith : 0 < 1 + molecularRatio ν γ cstar L)).2 ?_ |>.trans hlo
    calc
      _ ≤ (Real.log 3 / 2 * γ * h) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (mul_nonneg (div_nonneg hlog.le (by norm_num)) hγ.1.le) (Nat.cast_nonneg _))
      _ = _ := by ring
  · refine hhi.trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsmall hlog.le).trans_eq (mul_inv_cancel₀ hlog.ne')

/-- Viscous precursor of Proposition 11.8. The projected moment at scale
(-N) is at least (ar csqrt{gamma h}) times the order-(p) norm
at the lagged scale. -/
theorem incrate_block_viscous (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j → ∀ (hJ₀ : J₀ = j + J + 1),
    ∃ crg γB : ℝ, 0 < crg ∧ crg ≤ 1 ∧ 0 < γB ∧ γB ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h := blockLength κ γ
      let pstar := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p ∈ Set.Icc 2 pstar, ∀ e v : Vec d, vecNorm e = 1 → vecNorm v = 1 →
      ∀ (N : ℤ) (hN : ((J₀ : ℤ) + 1) * h + 2 ≤ N),
      molecularRatio M.nu γ cstar (-N + 2) ≤ 1 →
        have hN' : -N + 2 ≤ -((j : ℤ) + 1) * h := by
          have hh : 0 ≤ h := Int.ceil_nonneg
            (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
          have hprod := mul_le_mul_of_nonneg_right (show (j : ℤ) + 1 ≤ (J₀ : ℤ) + 1 by rw [hJ₀]; omega) hh
          linarith
        ENNReal.ofReal (Real.sqrt (Real.log 3 / (16 * ((d : ℝ) + 2))) * Real.sqrt (γ * h)) *
          structureFn M v p (-((j : ℤ) + 1) * h) (-N) hN' ^ (1 / p) ≤
          (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            |vecDot v (matVecMul (cubeMatrix M.nu_pos 0 0 (cube (latticePt (-N) y) (-N)) ω) e)| ^ p)
              ∂M.P.toMeasure) ^ (1 / p) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Jf, HF⟩ := incrate_block_main d hd cstar hcstar κ hκ
  obtain ⟨Jr, HR⟩ := incrate_block_remainder d hd cstar hcstar κ hκ
  obtain ⟨cm, Cm, D, γm, hcm, hcm₁, hCm, hD, hγm, hγmmax, HM⟩ :=
    Exports.structureFunction_almostMonotone_of_le_blockLength d hd cstar hcstar κ hκ
  refine ⟨max Jf Jr, fun J j J₀ hJ _ hj hJ₀ ↦ ?_⟩
  obtain ⟨Cf, cf, hCf, hcf, hcf₁, HF⟩ := HF J j J₀ ((le_max_left _ _).trans hJ) hj hJ₀
  obtain ⟨Cr, cr, hCr, hcr, hcr₁, HR⟩ := HR J j J₀ ((le_max_right _ _).trans hJ) hj hJ₀
  let c := min cm (min cf cr)
  have hc : 0 < c := lt_min hcm (lt_min hcf hcr)
  have hcm' : c ≤ cm := min_le_left _ _
  have hcf' : c ≤ cf := (min_le_right _ _).trans (min_le_left _ _)
  have hcr' : c ≤ cr := (min_le_right _ _).trans (min_le_right _ _)
  have hc₁ := hcm'.trans hcm₁
  obtain ⟨γf, hγf, _, HF⟩ := HF c hc hcf'
  obtain ⟨γr, hγr, _, HR⟩ := HR c hc hcr'
  let s := Real.sqrt (Real.log 3 / (16 * ((d : ℝ) + 2)))
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hd₂ : 0 < (d : ℝ) + 2 := by positivity
  have hs₀ : 0 < s := Real.sqrt_pos.2 (div_pos hlog₃ (by positivity))
  have hs₂ : s ^ 2 = Real.log 3 / (16 * ((d : ℝ) + 2)) := Real.sq_sqrt (by positivity)
  let H := max (max 1 (2 * D)) (max ((Cm / Real.log 2) ^ 2)
    (max ((d : ℝ) ^ 2 * Cf / (4 * s ^ 2)) (6 * Cr ^ 2 / s ^ 2)))
  let ε := min ((c / 4) ^ 2) (Real.log 3)⁻¹
  have hε : 0 < ε := lt_min (by positivity) (inv_pos.2 hlog₃)
  obtain ⟨γt, hγt, hγtmax, HT⟩ := exconv_blockLength_threshold hκ.1 H hε
  refine ⟨c, min (min γf γr) (min γm γt), hc, hc₁, lt_min (lt_min hγf hγr) (lt_min hγm hγt),
    ((min_le_right _ _).trans (min_le_right _ _)).trans hγtmax, ?_⟩
  intro γ hγ hγB h pstar
  have hγf' := hγB.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγr' := hγB.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγm' := hγB.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγt' := hγB.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγmax := hγt'.trans hγtmax
  obtain ⟨hH, hε'⟩ := HT γ hγ hγt'
  have hh₁ : 1 ≤ (h : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hH
  have hh₀ : 0 < h := by exact_mod_cast (show (0 : ℝ) < h by linarith)
  have hγh : 0 < γ * (h : ℝ) := mul_pos hγ (by exact_mod_cast hh₀)
  have hsmall : γ * (h : ℝ) ≤ (Real.log 3)⁻¹ := hε'.trans (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · have hb := Real.sqrt_le_sqrt (hε'.trans (min_le_left _ _))
    rw [Real.sqrt_sq (show 0 ≤ c / 4 by positivity)] at hb
    dsimp only [pstar]
    rw [Real.rpow_neg hγh.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.2 hγh)]
    linarith
  intro M hM hR p hp e v he hv N hN hmol hN'
  let n : ℤ := -N
  let L : ℤ := -h
  let L' : ℤ := -((j : ℤ) + 1) * h
  let ν := M.nu
  have hh : blockLength κ M.gamma = h := by rw [hM.1]
  obtain ⟨r, b, hb, hm, hL, hL', hnL'⟩ :=
    incrate_final_residue (n := n) hh₀ (show j + 1 ≤ J₀ by omega) (by simpa only [n, neg_neg] using hN)
  let rM : Fin (blockLength κ M.gamma).toNat := ⟨r, by rw [hh]; exact r.isLt⟩
  have hmM : 0 = residueScale n (blockLength κ M.gamma) rM b := by simpa only [hh, rM] using hm
  have hLM : L = residueScale n (blockLength κ M.gamma) rM (b - 1) := by simpa only [hh, rM] using hL
  have hL'M : L' = residueScale n (blockLength κ M.gamma) rM (b - 1 - j) := by simpa only [hh, rM] using hL'
  have hsep : L' < L := by
    dsimp [L', L]
    have := mul_pos (show (0 : ℤ) < j by omega) hh₀
    linarith
  have hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ 0 := ⟨hnL', hsep.le, neg_nonpos.mpr hh₀.le⟩
  have hspan : 0 - L' ≤ J₀ * blockLength κ γ := by
    change 0 - (-((j : ℤ) + 1) * h) ≤ (J₀ : ℤ) * h
    rw [neg_mul, sub_neg_eq_add, zero_add]
    exact mul_le_mul_of_nonneg_right (by omega) hh₀.le
  have hD' : D * (1 + molecularRatio M.nu γ cstar (n + 2)) ≤ (h : ℝ) := calc
    _ ≤ 2 * D := by
      calc
        _ ≤ D * 2 := mul_le_mul_of_nonneg_left (by linarith only [hmol]) (by linarith)
        _ = _ := mul_comm _ _
    _ ≤ H := (le_max_right 1 (2 * D)).trans (le_max_left _ _)
    _ ≤ _ := hH
  have hr : (γ, p) ∈ admissibleRange κ c γt := ⟨hγ, hγt', hp.1, hp.2⟩
  obtain ⟨hhcast, _, hpγh, _, _, _⟩ :=
    recurrence_blockLength_range hκ.1 hc hc₁ hγtmax hr
  have hExp : Cm * p * Real.sqrt γ ≤ Real.log 2 := by
    have hK : (Cm / Real.log 2) ^ 2 ≤ (h : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hH
    have hK' : Cm ^ 2 ≤ Real.log 2 ^ 2 * (h : ℝ) := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hlog₂)] at hK
      rwa [mul_comm] at hK
    have hcast : ((h.toNat : ℕ) : ℝ) = h := by exact_mod_cast hhcast
    rw [hcast] at hpγh
    apply le_of_sq_le_sq _ hlog₂.le
    rw [mul_pow, mul_pow, Real.sq_sqrt hγ.le]
    calc
      _ ≤ Real.log 2 ^ 2 * (h : ℝ) * p ^ 2 * γ := by gcongr
      _ = Real.log 2 ^ 2 * (p ^ 2 * γ * h) := by ring
      _ ≤ Real.log 2 ^ 2 * 1 := mul_le_mul_of_nonneg_left
        (hpγh.trans (pow_le_one₀ hc.le hc₁)) (sq_nonneg _)
      _ = _ := mul_one _
  have hpM : p ≤ cm * (γ * h) ^ (-(1 / 2 : ℝ)) :=
    hp.2.trans (mul_le_mul_of_nonneg_right hcm' (Real.rpow_nonneg hγh.le _))
  obtain ⟨hS, hMono⟩ := HM γ hγ hγm' p hp.1 hpM M hM hR n hD' e v he hv
  have hAM : AlmostMonotone M n e v p κ rM 2 (b - 1) := by
    intro a a' haa' _
    let k (i : ℕ) : ℤ := n + 2 + (rM : ℕ) + (i : ℤ) * h
    have hk (i : ℕ) : n + 2 ≤ k i := by
      have := mul_nonneg (Int.natCast_nonneg i) hh₀.le
      dsimp [k]
      omega
    have hle : k a ≤ k a' := by
      have := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr haa') hh₀.le
      dsimp [k]
      omega
    have hdvd : h ∣ k a' - k a := ⟨(a' : ℤ) - a, by dsimp [k]; ring⟩
    have hx : ENNReal.ofReal (Real.exp (Cm * p * Real.sqrt γ)) ≤ ENNReal.ofReal 2 :=
      ENNReal.ofReal_le_ofReal (by rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_le_exp.mpr hExp)
    simp only [rM, hh]
    exact ⟨(hS _ (hk a)).1, (hS _ (hk a)).2,
      (hMono _ _ (hk a) hle (Or.inl hdvd)).trans (mul_le_mul_left hx _),
      (hMono _ _ le_rfl (hk a') (Or.inr rfl)).trans (mul_le_mul_left hx _)⟩
  have hτMol : molecularRatio ν γ cstar L ≤ 1 :=
    ((tau_properties cstar hcstar γ ⟨hγ, hγmax⟩ ν M.nu_pos).2.2.2 (hs.1.trans hs.2.1)).trans hmol
  have hτsmall : γ * ((0 - L).toNat : ℝ) ≤ (Real.log 3)⁻¹ := by
    have heq : (((0 - L).toNat : ℕ) : ℤ) = h := by omega
    have heq' : (((0 - L).toNat : ℕ) : ℝ) = h := by exact_mod_cast heq
    simpa only [heq'] using hsmall
  obtain ⟨hτlo, hτhi⟩ := incrate_viscous_clock cstar hcstar ⟨hγ, hγmax⟩ M.nu_pos hτMol hτsmall
  have hτlo' : Real.log 3 / 2 * γ * h ≤ tau ν γ cstar L (0 - L).toNat := by
    have heq : (((0 - L).toNat : ℕ) : ℤ) = h := by omega
    have heq' : (((0 - L).toNat : ℕ) : ℝ) = h := by exact_mod_cast heq
    simpa only [heq'] using hτlo
  let b₀ := s * Real.sqrt (γ * h)
  have hb₀ : 0 ≤ b₀ := mul_nonneg hs₀.le (Real.sqrt_nonneg _)
  have hb₂ : b₀ ^ 2 = s ^ 2 * (γ * h) := by
    dsimp [b₀]
    rw [mul_pow, Real.sq_sqrt hγh.le]
  have hFcut : (d : ℝ) ^ 2 * Cf ≤ (4 * s ^ 2) * h := by
    have h := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hH
    exact ((div_le_iff₀ (by positivity : 0 < 4 * s ^ 2)).1 h).trans_eq (mul_comm _ _)
  have hRcut : 6 * Cr ^ 2 ≤ s ^ 2 * h := by
    have h := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hH
    exact ((div_le_iff₀ (sq_pos_of_pos hs₀)).1 h).trans_eq (mul_comm _ _)
  have hGain : (2 * b₀) ^ 2 ≤ tau ν γ cstar L (0 - L).toNat / ((d : ℝ) + 2) -
      (d : ℝ) ^ 2 * (Cf * γ) := by
    have hA := mul_le_mul_of_nonneg_right hFcut hγ.le
    have hB := (div_le_div_iff_of_pos_right hd₂).2 hτlo'
    have hE : (Real.log 3 / 2 * γ * h) / ((d : ℝ) + 2) = 8 * (s ^ 2 * (γ * h)) := by
      rw [hs₂]
      field_simp [hd₂.ne']
      ring
    rw [hE] at hB
    rw [mul_pow, hb₂]
    linarith only [hA, hB]
  have hLoss : 6 * Cr ^ 2 * γ ≤ b₀ ^ 2 := by
    rw [hb₂]
    linarith only [mul_le_mul_of_nonneg_right hRcut hγ.le]
  have hmain := HF γ p ⟨hγ, hγf', hp.1, hp.2⟩ M hM hR hs hsep (neg_neg_of_pos hh₀) hspan
    e v he (a := (2 * b₀) ^ 2) (sq_nonneg _) hτhi hGain
  have hrem := HR γ p ⟨hγ, hγr', hp.1, hp.2⟩ M hM hR n e v he hv rM b hb hAM 0 L L' hmM hLM hL'M hs
  obtain ⟨hS₀, hS₁⟩ := hS L' hs.1
  rw [incrate_grand_mass M ⟨hγ, hγmax⟩ hcstar hM hR he hv hp.1 hs hS₁] at hmain
  rw [structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγmax⟩ M hM hR n e v he hv p hp.1 L' hs.1]
  have hout := incrate_block_readout M ⟨hγ, hγmax⟩ hcstar hM hR he hv hp.1 hs (a := 2 * b₀) (mul_nonneg (by norm_num) hb₀) hb₀
    hS₀ hS₁ hmain (hrem.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hLoss) _))
  simpa only [show 2 * b₀ - b₀ = b₀ by ring] using hout

end IntermittentField
