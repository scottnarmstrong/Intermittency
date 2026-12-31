module

public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Ext.Roots.ExpansionA
import AnomalousScaling.Ext.Tree.TransferRange
import AnomalousScaling.Root.CountBC.SumExpansion
import AnomalousScaling.Root.Threshold.Rare
import AnomalousScaling.Common.Range.Arithmetic

/-!
# The root expansions of the bad errors and of the bad-field polynomial

AZ `sections/08-weighted.tex:227-229` (after Definition d.wt.bad): at every root `(v, c)` each
`X_{v,i}` has the expansion of Theorem t.root.expansion(a), and `Π_v` has an admissible expansion
of rate zero and degree at most `3N` with `𝔫_q(Π_v) ≤ (h + 1) γ^{10}` for `q ≤ 8 q_* p`,
`q_* = 16 (D + 3)`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- Each `X_{v,i}` has at every root `(v, c)` an expansion of rate zero and degree at most three,
with `𝔫_q ≤ C √(pγ)` for `q ≤ Q p`. -/
theorem exists_wtChildren_badError_expansion_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32)) {cT Ct Q : ℝ} (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct)
    (hQ : 1 ≤ Q) {Nstar : ℕ} (hNstar : 1 ≤ Nstar) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧ ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ (v : Window d) (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T →
      ∀ i ∈ Finset.Icc v.scale (v.scale + h), ∀ (CX δcnt ε₀ : ℝ) (D aStar : ℕ), 3 ≤ D →
        ∃ (ι : Type) (_ : Countable ι)
          (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T v cv s₀
            (rStar cT cstar γ h) ι fun ω ↦ ENNReal.ofReal (badError M.nu (sigmaBar M) h v i ω)),
          (∀ j, (E.index j).Admissible D aStar ∧ (E.index j).rate = 0 ∧
            (E.index j).factors.length ≤ 3) ∧
          ∀ q ∈ Set.Icc 1 (Q * p),
            E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal q) ≤
              ENNReal.ofReal (C * Real.sqrt (p * γ)) := by
  obtain ⟨Chom, -, hroot⟩ := root_expansion_a_of_one_le d hd cstar κ hcstar hκ
  obtain ⟨C, c₀, hC, hc₀, hroot⟩ := hroot Chom le_rfl Nstar s₀ hs₀ cT hcT Ct hCt
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hsQ : 1 ≤ Real.sqrt Q := Real.one_le_sqrt.2 hQ
  refine ⟨2 * C * Real.sqrt Q, c₀,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_two hC) hsQ, hc₀,
    fun c hc ↦ ?_⟩
  obtain ⟨γa, hγa, hroot⟩ := hroot c hc
  obtain ⟨γs, hγs, -, hsmall⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ.1 1
    (a := 1 / 2) (by norm_num) 2 (div_pos hc₀.1 hQ0)
  refine ⟨min γa γs, ⟨lt_min hγa.1 hγs, (min_le_left ..).trans hγa.2⟩, ?_⟩
  intro γ p hr M hM hrot h hh v cv T hroot' i hi CX δcnt ε₀ D aStar hD
  have hγ : 0 < γ := hr.1
  have hγ1 : γ ≤ 1 := (hr.2.1.trans ((min_le_left ..).trans hγa.2)).trans (by norm_num)
  have hp : 1 ≤ p := hr.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hh1, hsm⟩ := hsmall γ hγ (hr.2.1.trans (min_le_right ..)) h hh
  have htoNat : (blockLength κ γ).toNat = h := by rw [← hh, Int.toNat_natCast]
  obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  -- the cube of `X_{v,i}` and its cutoff
  set j : ℤ := if i < v.scale + h then i else v.scale with hj
  set L : ℤ := if i < v.scale + h then v.scale + h else v.scale with hL
  have hhN : (h : ℤ) ≤ (Nstar : ℤ) * h :=
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by exact_mod_cast hNstar)
  have hjL : j ≤ L ∧ v.scale ≤ j ∧ j ≤ v.scale + (Nstar : ℤ) * h + 10 ∧ v.scale ≤ L := by
    simp only [hj, hL]
    split <;> omega
  have H := hroot γ p hγ (hr.2.1.trans (min_le_left ..)) hp hr.2.2.2 M hM hrot v cv T
  dsimp only at H
  rw [htoNat] at H
  obtain ⟨ι, hι, E, hE, -, hnorm⟩ := H hroot' v.centre j L v.centre_mem hjL.2.1 hjL.2.2.1
    hjL.2.2.2 (1 / 32) ⟨hs₀.2, by norm_num⟩ CX δcnt ε₀ D aStar hD
  have hY : ∀ ω, badError M.nu (sigmaBar M) h v i ω =
      homogErrorS (1 / 32) v.rot v.centre j
        (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu v.rot v.centre j L ω)
        (Annealed.sigmaBar M (min j L)) := fun ω ↦ by
    rw [min_eq_left hjL.1]
    by_cases hlt : i < v.scale + h
    · simp only [hj, hL, ite_eq_left hlt]
      rw [badError_of_lt M.nu (sigmaBar M) hlt, rootCutoffShift, ite_eq_left hlt.le]
      rfl
    · have h0 : rootCutoffShift M.nu v.rot v.centre v.scale v.scale ω = 0 := by
        rw [rootCutoffShift, ite_eq_left le_rfl]
        ext a b
        change volumeAverage _ (fun z ↦
          (coeffField M.nu v.scale ω z - coeffField M.nu v.scale ω z) a b) = 0
        simp only [sub_self, Matrix.zero_apply, volumeAverage, integral_zero, mul_zero]
      simp only [hj, hL, ite_eq_right hlt, h0, sub_zero]
      rw [le_antisymm hi2 (not_lt.1 hlt), badError_top]
      rfl
  obtain rfl : M.gamma = γ := hM.1
  refine ⟨ι, hι, ⟨E.coeff, E.measurable_coeff, E.index, ?_⟩, fun k ↦ ?_, fun q hq ↦ ?_⟩
  · filter_upwards [E.dominates] with ω hω
    rw [hY ω]
    exact hω
  · obtain ⟨hadm, hrate, n, hn, hfac⟩ := hE k
    exact ⟨hadm, hrate, by rw [hfac, List.length_replicate]; exact hn⟩
  have hps : p * Real.sqrt M.gamma ≤ 1 := by
    have h1 := hr.2.2.2
    rw [← hh, Int.cast_natCast, Real.rpow_neg (mul_nonneg hγ.le (Nat.cast_nonneg _)),
      ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 (mul_pos hγ
        (zero_lt_one.trans_le hh1)))] at h1
    refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hp0.le)
      (h1.trans (hc.2.trans hc₀.2))
    exact le_mul_of_one_le_right hγ.le hh1
  have hqc : q ≤ c₀ / (M.gamma * (h : ℝ) ^ 2) := by
    rw [le_div_iff₀ (mul_pos hγ (pow_pos (zero_lt_one.trans_le hh1) 2))]
    rw [← Real.sqrt_eq_rpow, Real.rpow_ofNat] at hsm
    calc q * (M.gamma * (h : ℝ) ^ 2)
        ≤ Q * p * (M.gamma * (h : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hq.2 (mul_nonneg hγ.le (sq_nonneg _))
      _ = Q * ((p * Real.sqrt M.gamma) * (Real.sqrt M.gamma * (h : ℝ) ^ 2)) := by
          linear_combination (-(Q * p * (h : ℝ) ^ 2)) * Real.mul_self_sqrt hγ.le
      _ ≤ Q * (1 * (c₀ / Q)) := by gcongr
      _ = c₀ := by rw [one_mul, mul_div_cancel₀ _ hQ0.ne']
  refine (hnorm q ⟨hq.1, hqc⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  have ht : max (0 : ℝ) ((j : ℝ) - L) = 0 :=
    max_eq_left (sub_nonpos.2 (by exact_mod_cast hjL.1))
  simp only [ht, add_zero, mul_zero, Real.rpow_zero, mul_one]
  have hmax : Real.sqrt (max p q * M.gamma) ≤ Real.sqrt Q * Real.sqrt (p * M.gamma) := by
    rw [← Real.sqrt_mul hQ0.le, ← mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (max_le (le_mul_of_one_le_left hp0.le hQ) hq.2) hγ.le)
  have hsγ : 1 + Real.sqrt M.gamma ≤ 2 := by
    linarith only [Real.sqrt_le_one.2 hγ1]
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  calc _ ≤ C * (Real.sqrt Q * Real.sqrt (p * M.gamma)) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmax hC0) hsγ
          (add_nonneg zero_le_one (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by ring

/-- **The expansion of `Π_v`** (`08:227-229`): at every root `(v, c)`, with `N` subject to (Q4),
`Π_v` has an expansion of rate zero and degree at most `3N`, with
`𝔫_q(Π_v) ≤ (h + 1) γ^{10}` for `q ≤ 8 q_* p`, `q_* = 16 (D + 3)`. -/
theorem exists_wtChildren_badPolynomial_expansion_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {cstar κ s₀ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32)) {cT Ct cb : ℝ} (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct)
    (hcb : 0 < cb) {Nstar : ℕ} (hNstar : 1 ≤ Nstar) {Estar : ℝ} {N : ℕ} (D : ℕ)
    (hE : (2 + (d : ℝ)) * Real.log 3 ≤ Estar)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4) :
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ pressureRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ (v : Window d) (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T →
      ∀ CX δcnt ε₀ : ℝ,
        ∃ (ι : Type) (_ : Countable ι)
          (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T v cv s₀
            (rStar cT cstar γ h) ι fun ω ↦
              ENNReal.ofReal (badPolynomial M.nu (sigmaBar M) cb N h v ω)),
          (∀ j, (E.index j).Admissible (3 * N) 0) ∧
          ∀ q ∈ Set.Icc 1 (8 * (16 * ((D : ℝ) + 3)) * p),
            E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal q) ≤
              ENNReal.ofReal (((h : ℝ) + 1) * γ ^ 10) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hE0 : 0 ≤ (2 + (d : ℝ)) * Real.log 3 := by positivity
  have hN0 : 0 < N := by
    have h1 := (le_max_right (Estar * κ / Real.log 3 + 20) _).trans_lt hN4
    have h2 := div_nonneg (hE0.trans hE) hlog3.le
    exact_mod_cast (show (0 : ℝ) < N by linarith only [h1, h2])
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  set Q : ℝ := 2 * N * (8 * (16 * ((D : ℝ) + 3))) with hQdef
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hQ : 1 ≤ Q := by
    refine one_le_mul_of_one_le_of_one_le (by linarith only [hN1]) (by linarith only [hD0])
  obtain ⟨C₁, c₀, hC₁, hc₀, hX⟩ := exists_wtChildren_badError_expansion_of_one_le d hd hcstar hκ hs₀ hcT
    hCt hQ hNstar
  set C : ℝ := max 2 C₁ with hCdef
  have hC1 : 1 ≤ C := one_le_two.trans (le_max_left ..)
  obtain ⟨γr, hγr, hγr', hrare⟩ := exists_threshold_rare hκ.1 hNs hN4 hC1
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γx, hγx, hX⟩ := hX c hc
  obtain ⟨γs, hγs, -, hlarge⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ.1 (max 1 cb⁻¹)
    one_pos 0 one_pos
  obtain ⟨γP, hγP, hlift⟩ := exists_transfer_order_threshold hκ.1 hcstar.1
  refine ⟨min γx (min γr (min γs γP)), ⟨lt_min hγx.1 (lt_min hγr (lt_min hγs hγP)),
    (min_le_left ..).trans hγx.2⟩, ?_⟩
  intro γ p hr M hM hrot h hh v cv T hroot CX δcnt ε₀
  have hγ : 0 < γ := hr.1
  have hp : 1 ≤ p := hr.2.2.1
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hrx : (γ, p) ∈ pressureRange κ c γx := ⟨hγ, hr.2.1.trans (min_le_left ..), hr.2.2⟩
  have hright : γ ≤ min γr (min γs γP) := hr.2.1.trans (min_le_right ..)
  have hrr : (γ, max p 2) ∈ admissibleRange κ 1 γr :=
    hlift hγ (hright.trans (min_le_left ..))
      (hright.trans ((min_le_right ..).trans (min_le_right ..))) hp
      (hc.2.trans hc₀.2) hr.2.2.2
  obtain ⟨hhlarge, -⟩ := hlarge γ hγ
    (hright.trans ((min_le_right ..).trans (min_le_left ..))) h hh
  have hh1 : (1 : ℝ) ≤ h := (le_max_left ..).trans hhlarge
  have hh0 : (0 : ℝ) < h := zero_lt_one.trans_le hh1
  set E₈ : ℝ := (2 + (d : ℝ)) * Real.log 3 with hE₈
  set t : ℝ := cb / h with ht
  have ht0 : 0 < t := div_pos hcb hh0
  have htC : (h : ℝ) ^ (-C) ≤ t := by
    have h1 : (h : ℝ) ^ (-C) ≤ (h : ℝ)⁻¹ * (h : ℝ)⁻¹ := by
      refine (Real.rpow_le_rpow_of_exponent_le hh1 (neg_le_neg (le_max_left 2 C₁))).trans_eq ?_
      rw [Real.rpow_neg hh0.le, Real.rpow_ofNat, sq, mul_inv]
    refine h1.trans ?_
    rw [ht, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((inv_le_comm₀ hh0 hcb).2 ((le_max_right ..).trans hhlarge))
      (inv_nonneg.2 hh0.le)
  have hCh : badConstant d h ≤ Real.exp (E₈ * h) := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h2 : (2 : ℝ) ≤ (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * h) := by
      refine le_trans (by norm_num : (2 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      exact one_le_mul_of_one_le_of_one_le (by linarith only [hd']) hh1
    refine (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg zero_le_three _)).trans_eq ?_
    rw [← Real.rpow_add three_pos, Real.rpow_def_of_pos three_pos, hE₈]
    congr 1
    ring
  set μ := completedLaw M with hμ
  set ρ := radiusProfile Ct p γ (rStar cT cstar γ h) with hρ
  set q₁ : ℝ := 8 * (16 * ((D : ℝ) + 3)) * p with hq₁
  set a : ℝ := Real.exp (E₈ * h) * (t ^ N)⁻¹ with ha
  have hX0 : ∀ i ω, 0 ≤ badError M.nu (sigmaBar M) h v i ω := fun i ω ↦ by
    unfold badError
    split <;> exact homogErrorS_nonneg (by norm_num) ..
  have hμ1 : μ Set.univ = 1 := @measure_univ _ (completedSigma M) μ inferInstance
  have hout : outsideSigma M v ≤ completedSigma M := outsideSigma_le_completedSigma M v
  -- the expansion of each term of `Π_v`
  have hterm : ∀ i ∈ Finset.Icc v.scale (v.scale + h), ∃ (ι : Type) (hι : Countable ι),
      let : Countable ι := hι
      ∃ E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T v cv s₀
          (rStar cT cstar γ h) ι (fun ω ↦ ENNReal.ofReal a *
            (1 * ENNReal.ofReal (badError M.nu (sigmaBar M) h v i ω) ^ N)),
        (∀ j, (E.index j).Admissible (3 * N) 0) ∧ ∀ q, E.norm CX ρ q ≤
          if q ∈ Set.Icc 1 (ENNReal.ofReal q₁) then ENNReal.ofReal (γ ^ 10) else ⊤ := by
    intro i hi
    obtain ⟨ι, hι, EX, hEX, hnX⟩ := hX hrx M hM hrot h hh v cv T hroot i hi CX δcnt ε₀ 3 0 le_rfl
    let EX' : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T v cv s₀
        (rStar cT cstar γ h) ι _ := EX
    let Eone : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T v cv s₀
        (rStar cT cstar γ h) Unit (fun _ ↦ 1) := Expansion.ofOutside measurable_const
    obtain ⟨-, F, hF, hnF⟩ := hrare 1 γ (max p 2) le_rfl hrr h hh hout (Z := fun _ ↦ 1) EX' Eone
      (dY := 3) (dΦ := 0) (aΦ := 0)
      (fun j ↦ ⟨(hEX j).2.2, (hEX j).2.1.le, (hEX j).1.2.2⟩)
      (fun _ ↦ by simp [Eone, Expansion.ofOutside, PureIndex.Admissible]) E₈ t hE0 hE ht0
      (fun _ ↦ ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg hE0 hh0.le)))
    refine ⟨_, inferInstance, F, fun j ↦ ?_, fun q ↦ ?_⟩
    · simpa only [Nat.mul_comm N 3, add_zero] using hF j
    split
    swap
    · exact le_top
    rename_i hq
    have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq.2
    refine hnF CX ρ q hq.1 hqt ?_ (Or.inl ⟨?_, htC⟩)
    · rw [show Eone = Expansion.ofOutside (Y := fun _ ↦ 1) measurable_const from rfl,
        Expansion.norm_ofOutside, eLpNorm_const _
          (mul_ne_zero two_ne_zero (zero_lt_one.trans_le hq.1).ne') (NeZero.ne μ), enorm_eq_self,
        hμ1, ENNReal.one_rpow, mul_one]
      exact ENNReal.one_le_ofReal.2 hC1
    · have hqr : q.toReal ≤ q₁ :=
        (ENNReal.toReal_le_toReal hqt ENNReal.ofReal_ne_top).2 hq.2 |>.trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      have hq1 : 1 ≤ q.toReal := by
        simpa only [ENNReal.toReal_one] using
          (ENNReal.toReal_le_toReal ENNReal.one_ne_top hqt).2 hq.1
      have e : 2 * (N : ℝ≥0∞) * q = ENNReal.ofReal (2 * N * q.toReal) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hqt]
      rw [e]
      refine (hnX (2 * N * q.toReal) ⟨?_, ?_⟩).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul (le_max_right ..) (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_right (le_max_left ..) hγ.le)) (Real.sqrt_nonneg _) (by positivity)))
      · exact one_le_mul_of_one_le_of_one_le (by linarith only [hN1]) hq1
      · rw [hQdef, mul_assoc (2 * (N : ℝ))]
        exact mul_le_mul_of_nonneg_left hqr (by positivity)
  obtain ⟨ι, hι, E, hEadm, hEn⟩ := Expansion.exists_finset_sum _ _ CX ρ _ hterm
  refine ⟨ι, hι, ⟨E.coeff, E.measurable_coeff, E.index, ?_⟩, hEadm, fun q hq ↦ ?_⟩
  · filter_upwards [E.dominates] with ω hω
    refine le_trans ?_ hω
    rw [badPolynomial, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (badConstant_pos _ _).le
        (pow_nonneg (div_nonneg (mul_nonneg hh0.le (hX0 i ω)) hcb.le) _)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [one_mul, ← ENNReal.ofReal_pow (hX0 i ω),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (h * badError M.nu (sigmaBar M) h v i ω / cb) ^ N =
        (t ^ N)⁻¹ * badError M.nu (sigmaBar M) h v i ω ^ N := by
      rw [← inv_pow, ← mul_pow, ht, inv_div]
      congr 1
      ring
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_right hCh
      (mul_nonneg (inv_nonneg.2 (pow_nonneg ht0.le _)) (pow_nonneg (hX0 i ω) _))
  · have hmem : ENNReal.ofReal q ∈ Set.Icc 1 (ENNReal.ofReal q₁) :=
      ⟨ENNReal.one_le_ofReal.2 hq.1, ENNReal.ofReal_le_ofReal hq.2⟩
    refine (hEn _).trans_eq ?_
    have hcard : (Finset.Icc v.scale (v.scale + h)).card = h + 1 := by
      rw [Int.card_Icc]
      omega
    simp only [ite_eq_left hmem, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (by positivity), ← Nat.cast_add_one, ENNReal.ofReal_natCast]

theorem exists_wtChildren_badError_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ s₀ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32)) {cT Ct Q : ℝ} (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct)
    (hQ : 1 ≤ Q) {Nstar : ℕ} (hNstar : 1 ≤ Nstar) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧ ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ (v : Window d) (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T →
      ∀ i ∈ Finset.Icc v.scale (v.scale + h), ∀ (CX δcnt ε₀ : ℝ) (D aStar : ℕ), 3 ≤ D →
        ∃ (ι : Type) (_ : Countable ι)
          (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T v cv s₀
            (rStar cT cstar γ h) ι fun ω ↦ ENNReal.ofReal (badError M.nu (sigmaBar M) h v i ω)),
          (∀ j, (E.index j).Admissible D aStar ∧ (E.index j).rate = 0 ∧
            (E.index j).factors.length ≤ 3) ∧
          ∀ q ∈ Set.Icc 1 (Q * p),
            E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal q) ≤
              ENNReal.ofReal (C * Real.sqrt (p * γ)) := by
  obtain ⟨C, c₀, hC, hc₀, H⟩ := exists_wtChildren_badError_expansion_of_one_le d hd hcstar hκ
    hs₀ hcT hCt hQ hNstar
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  exact ⟨γ₀, hγ₀, fun hr ↦ H (admissibleRange_subset_pressureRange _ _ _ hr)⟩

theorem exists_wtChildren_badPolynomial_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d)
    {cstar κ s₀ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32)) {cT Ct cb : ℝ} (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct)
    (hcb : 0 < cb) {Nstar : ℕ} (hNstar : 1 ≤ Nstar) {Estar : ℝ} {N : ℕ} (D : ℕ)
    (hE : (2 + (d : ℝ)) * Real.log 3 ≤ Estar)
    (hNs : Estar + max 1 (20 * Real.log 3 / κ) < N * s₀ * Real.log 3)
    (hN4 : max (Estar * κ / Real.log 3 + 20) (Estar / Real.log 3 + 2) < (N : ℝ) / 4) :
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
      ∀ (v : Window d) (cv : ℤ) (T : Finset ℤ), IsRoot h Nstar v cv T →
      ∀ CX δcnt ε₀ : ℝ,
        ∃ (ι : Type) (_ : Countable ι)
          (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T v cv s₀
            (rStar cT cstar γ h) ι fun ω ↦
              ENNReal.ofReal (badPolynomial M.nu (sigmaBar M) cb N h v ω)),
          (∀ j, (E.index j).Admissible (3 * N) 0) ∧
          ∀ q ∈ Set.Icc 1 (8 * (16 * ((D : ℝ) + 3)) * p),
            E.norm CX (radiusProfile Ct p γ (rStar cT cstar γ h)) (ENNReal.ofReal q) ≤
              ENNReal.ofReal (((h : ℝ) + 1) * γ ^ 10) := by
  obtain ⟨c₀, hc₀, H⟩ := exists_wtChildren_badPolynomial_expansion_of_one_le d hd hcstar hκ
    hs₀ hcT hCt hcb hNstar D hE hNs hN4
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  exact ⟨γ₀, hγ₀, fun hr ↦ H (admissibleRange_subset_pressureRange _ _ _ hr)⟩

end AnomalousScaling.Weighted
