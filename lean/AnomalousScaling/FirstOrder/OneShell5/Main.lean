module

public import AnomalousScaling.Interfaces.Section3
import AnomalousScaling.FirstOrder.OneShell5.Rows
import AnomalousScaling.FirstOrder.OneShell5.Budget
public import AnomalousScaling.FirstOrder.OneShell12.ReductionWeighted
import AnomalousScaling.FirstOrder.OneShellA.Main
public import AnomalousScaling.Ext.Tree.PressureRange
import AnomalousScaling.Ext.Roots.Profile
import AnomalousScaling.Weighted.Moments.Bounds

/-!
# One-shell changes of the coarse slope

Step 5 of AZ Section 13 supplies the shell inputs to the weighted
reduction. Its conclusion is Proposition 3.16(b).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm vecNorm)
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- **AZ, Lemma 14.9**: Proposition 3.16(b) in the pressure range, for a family `𝒲 t` of classes of
weights of mean one with the moment bounds at the root at the choice `P` of the parameters of
Section 8. The index `t` has the role of `C₁`: only `C` and `γ₀` depend on it, and `c₀` does not.
The choice `P` is any one of the filter `choices` with the span `N_* = j + 3J + 3` of the source, so
one choice serves for this lemma and the other ones of Section 14 (`exists_common_choice`).

The only differences from the source: the hypothesis `𝓗₂(b - 1)` is not needed, and the weight need
not have the bounds at the children. -/
theorem one_shell_changes_b_of_weight (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (J j J₀ : ℕ) (hJ : 1 ≤ J) (hj : 2 * J + 2 ≤ j) (hJ₀ : J₀ = j + J + 1) :
    ∀ᶠ P in LocalStability.choices d cstar κ (j + 3 * J + 3),
    ∀ (Λ : Type*) (𝒲 : Λ → LocalStability.WeightClass d κ), LocalStability.RootMomentsAt 𝒲 cstar P →
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ t : Λ, ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    ∀ w ∈ 𝒲 t M p n r (b - 1 - j) i.1.2,
      Measurable[sigmaLE M L' (closure (cube (latticePt n i.1.2) L'))] w →
      ∫⁻ ω, w ω ∂M.P.toMeasure = 1 →
      ∫⁻ ω, (1 + w ω) *
        ∑ k ∈ Finset.Ioc L' m, ENNReal.ofReal (Real.sqrt γ) *
          M.P.toMeasure.completion⁻[fun ω' ↦ ∫⁻ j', ENNReal.ofReal
            (matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' j') ^ 4)
              ∂Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) M.P.toMeasure |
            sigmaLE M L' Set.univ] ω ^ (1 / 4 : ℝ) ∂M.P.toMeasure.completion ≤
        ENNReal.ofReal (C * γ) := by
  classical
  let Ns := j + 3 * J + 3
  have hNs : 1 ≤ Ns := by dsimp only [Ns]; omega
  have hNs' : j + 1 ≤ Ns := by dsimp only [Ns]; omega
  have hNsR : (1 : ℝ) ≤ Ns := by exact_mod_cast hNs
  have hj₂ : 2 ≤ j := by omega
  let s : ℝ := (128 * (Ns : ℝ))⁻¹
  have hs : 0 < s := by dsimp only [s]; positivity
  have hsN : s * (128 * (Ns : ℝ)) ≤ 1 := by
    dsimp only [s]
    rw [inv_mul_cancel₀ (by positivity)]
  refine ⟨1, ⟨one_pos, le_rfl⟩, fun cT hcT ε₀ δcnt CX hε hδ hCX _ s₀ hs₀0 hs₀' ↦ ?_⟩
  have hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32) := ⟨hs₀0, (hs₀'.trans_le (min_le_left _ _)).le⟩
  have hst : s₀ ≤ s / 8 := (hs₀'.trans_le (min_le_right _ _)).le
  obtain ⟨Er, HR⟩ := fo_oneShell_reduction_rows d hd hcstar hκ j Ns hj₂ hNs'
    hs hsN hs₀ hst hcT hε hδ hCX
  refine ⟨Er, 0, fun E N D hEr hNa hNb hD ↦ ?_⟩
  obtain ⟨Ct₁, _, HR⟩ := HR E N D hEr hNa hNb hD
  refine ⟨max 1 Ct₁, le_max_left _ _, fun Ct hCt Λ 𝒲 h𝒲 ↦ ?_⟩
  obtain ⟨Cr, cr, hCr, hcr, HR⟩ := HR Ct ((le_max_right _ _).trans hCt)
  let Cr' : ℝ := 4 ^ D * Cr
  have hCrCr' : Cr ≤ Cr' := le_mul_of_one_le_left (zero_le_one.trans hCr) (one_le_pow₀ (by norm_num))
  let Cstep := max Cr ((2 * ((j : ℝ) + 1)) * Cr')
  obtain ⟨cw, hcw, HW⟩ := one_shell_reduction_of_weight h𝒲 Cstep (hCr.trans (le_max_left _ _))
  obtain ⟨γB, hγB, _, HB⟩ := oneShell_remainder_budget hκ.1 j
  refine ⟨min cr cw, lt_min hcr.1 hcw.1, (min_le_left _ _).trans hcr.2, fun t ↦ ?_⟩
  obtain ⟨C, hC, HW⟩ := HW t
  refine ⟨C, hC, ?_⟩
  intro c hc hc₀
  obtain ⟨γR, hγR, HR⟩ := HR c ⟨hc, hc₀.trans (min_le_left _ _)⟩
  obtain ⟨γW, hγW, HW⟩ := HW c ⟨hc, hc₀.trans (min_le_right _ _)⟩
  obtain ⟨γP, hγP, HP⟩ := exists_orderOne_threshold hκ.1 hcstar.1 hc
  refine ⟨min γR (min γW (min γB γP)), lt_min hγR.1 (lt_min hγW.1 (lt_min hγB hγP)),
    (min_le_left _ _).trans hγR.2, ?_⟩
  intro γ p hr M hM hR n r b hb m L L' hm hL hL' hs' i w hw hwm hw1
  obtain rfl : M.gamma = γ := hM.1
  obtain ⟨hγR', hγW', hγB', hγP'⟩ : M.gamma ≤ γR ∧ M.gamma ≤ γW ∧ M.gamma ≤ γB ∧ M.gamma ≤ γP := by
    simpa only [le_min_iff] using hr.2.1
  obtain ⟨htwo, hprof⟩ := HP M.gamma p hr.1 hγP' hr.2.2.1
  -- Raise only the shell estimates' order. The weight and its induction stay at p.
  let p' := max p 2
  have horder : 2 ≤ p' ∧ p' ≤ c * (M.gamma * blockLength κ M.gamma) ^ (-(1 / 2 : ℝ)) :=
    ⟨le_max_right _ _, max_le hr.2.2.2 htwo⟩
  have hRγ : (M.gamma, p') ∈ admissibleRange κ c γR := ⟨hr.1, hγR', horder⟩
  have hWγ : (M.gamma, p) ∈ pressureRange κ c γW := ⟨hr.1, hγW', hr.2.2⟩
  have hBγ : (M.gamma, p') ∈ admissibleRange κ c γB := ⟨hr.1, hγB', horder⟩
  let h := (blockLength κ M.gamma).toNat
  have hbl : (h : ℤ) = blockLength κ M.gamma := Int.toNat_of_nonneg (Int.ceil_nonneg
    (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hLNat : L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j : ℕ) := by
    have h₁ : 1 ≤ b := by omega
    have h₂ : j ≤ b - 1 := by omega
    simpa only [Int.natCast_sub h₂, Int.natCast_sub h₁, Nat.cast_one] using hL'
  have hgap : m - L = h := by rw [hm, hL, hbl]; unfold residueScale; ring
  have hgap' : L - L' = j * h := by rw [hL, hL', hbl]; unfold residueScale; ring
  have hspan : m - L' = (j + 1 : ℤ) * h := by linarith only [hgap, hgap']
  let V := AnomalousScaling.TwoLevel.rootWindow n L' i.1.2 hs'.1 fun k ↦ by
    have hdvd := (pow_dvd_pow (3 : ℤ)
      (Int.toNat_le_toNat (sub_le_sub_right (sub_le_sub_right hs'.2.1 2) n))).trans (i.2.1.1 k)
    simpa only [Pi.sub_apply, sub_add_cancel] using dvd_add (i.2.2.1 k) hdvd
  obtain ⟨T, hTa, hT⟩ := marked_residue_root (n := n) (r := r.val) (b := b - 1 - j)
    (h := h) (Nstar := Ns) (V := V) (by
      change L' = residueScale n h r (b - 1 - j : ℕ)
      simpa only [hbl] using hLNat)
  let shells := Finset.Ioc L' m
  let x := M.gamma ^ (1 / 2 - 1 / 128 : ℝ) * (h : ℝ) ^ 8 * Real.sqrt ((p' + h) * M.gamma)
  have hx : 0 ≤ x := by dsimp only [x]; have := hr.1; positivity
  let ρ₀ := ENNReal.ofReal (Cr * x)
  let ρ := ENNReal.ofReal (Cr' * x)
  have hρ₀ : ρ₀ ≤ ρ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCrCr' hx)
  have hrows (k : shells) := HR hRγ M hM hR n L' L m
    hgap hgap' hs' i V rfl rfl T hT k
    (Finset.mem_Ioc.1 k.2).1 (Finset.mem_Ioc.1 k.2).2
  choose cent rem Y F hcm hrm hd' hcent hrem hy ha hn using hrows
  let cent' (k : ℤ) := if hk : k ∈ shells then cent ⟨k, hk⟩ else 0
  let rem' (k : ℤ) := if hk : k ∈ shells then rem ⟨k, hk⟩ else 0
  let Y' (k : ℤ) := if hk : k ∈ shells then Y ⟨k, hk⟩ else 0
  let F' (k : shells) : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V L' s₀
      (rStar cT cstar M.gamma h) (OneShellGoodIndex ⊕ OneShellRareIndex N) (Y' k) := by
    refine ⟨(F k).coeff, (F k).measurable_coeff, (F k).index, ?_⟩
    simpa only [Y', dite_eq_left k.2] using (F k).dominates
  have hρ : ENNReal.ofReal (Real.sqrt M.gamma) * (∑ _k ∈ shells, ρ) ≤ ENNReal.ofReal (Cstep * M.gamma) := by
    have hCr₀ : 0 ≤ Cr' := zero_le_one.trans (hCr.trans hCrCr')
    rw [show ρ = ENNReal.ofReal (Cr' * x) from rfl,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg hCr₀ hx),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Finset.mul_sum, mul_left_comm]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left (HB hc.le (hc₀.trans ((min_le_left _ _).trans hcr.2))
      hBγ h hbl L' m hspan) hCr₀).trans
        ((by ring : Cr' * ((2 * ((j : ℝ) + 1)) * M.gamma) = (2 * ((j : ℝ) + 1) * Cr') * M.gamma).le.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.1.le))
  refine HW M.gamma p hWγ M hM hR n r b j m L L' hLNat hs' i w hw hwm hw1
    T hTa hT cent' rem' ?_ ?_ ?_ (fun _ ↦ ρ) Y' ?_ ?_ ?_
    (OneShellGoodIndex ⊕ OneShellRareIndex N) F' ?_ ?_ hρ
  · intro k hk
    have hk' : k ∈ shells := hk
    simpa only [cent', dite_eq_left hk'] using (hcm ⟨k, hk'⟩).aemeasurable
  · intro k hk
    have hk' : k ∈ shells := hk
    simpa only [rem', dite_eq_left hk'] using (hrm ⟨k, hk'⟩).aemeasurable
  · intro k hk
    have hk' : k ∈ shells := hk
    simpa only [cent', rem', dite_eq_left hk'] using hd' ⟨k, hk'⟩
  · intro k hk
    have hk' : k ∈ shells := hk
    have hCk : ENNReal.ofReal (Cr * Real.sqrt M.gamma * oneShellWeight M.gamma L m k) ≤
        ENNReal.ofReal (Cstep * Real.sqrt M.gamma * oneShellWeight M.gamma L m k) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
        (oneShellWeight_nonneg M.gamma (Finset.mem_Ioc.1 hk).2))
    simpa only [cent', dite_eq_left hk'] using (hcent ⟨k, hk'⟩).trans (ae_of_all _ fun _ ↦ hCk)
  · intro k hk
    have hk' : k ∈ shells := hk
    refine le_trans ?_ hρ₀
    simpa only [rem', dite_eq_left hk', ρ₀, x, h, mul_assoc, ENNReal.ofReal_ofNat] using hrem ⟨k, hk'⟩
  · intro k hk
    have hk' : k ∈ shells := hk
    simpa only [rem', Y', dite_eq_left hk'] using hy ⟨k, hk'⟩
  · intro k a
    have h := ha k a
    exact ⟨h.1, h.2.1.trans (Nat.zero_le 32), h.2.2⟩
  · intro k
    let rs := rStar cT cstar M.gamma h
    let q (u : ℝ) := ENNReal.ofReal (16 * ((D : ℝ) + 3) * u)
    have hq : q p ≤ q p' := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    have hbase := hprof h hbl cT hcT.1.le hcT.2 Ct ((le_max_left _ _).trans hCt)
    have hindex (α) := ha k α
    have hnorm := (F' k).norm_le_pow_mul_norm_of_profile CX (K := 4) (N := D) (by norm_num)
      hbase (fun α ↦ ⟨Nat.le_zero.mp (hindex α).2.1, (hindex α).1, (hindex α).2.2⟩) (q p)
    have hrow : (F' k).norm CX (radiusProfile Ct p' M.gamma rs) (q p') ≤ ρ₀ := by
      simpa only [Expansion.norm, F', ρ₀, x, h, q, rs, mul_assoc] using hn k
    refine hnorm.trans
      ((mul_le_mul_right ((Expansion.norm_mono (F' k) CX _ hq).trans hrow) _).trans_eq ?_)
    dsimp only [ρ, ρ₀, Cr']
    rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 4),
      ← ENNReal.ofReal_mul (by positivity), mul_assoc]

/-- Proposition 3.16(b) in the pressure range, with the original induction hypothesis. -/
theorem one_shell_changes_b_of_one_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (J j J₀ : ℕ) (hJ : 1 ≤ J) (hj : 2 * J + 2 ≤ j) (hJ₀ : J₀ = j + J + 1) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
      ∫⁻ ω, (structureFunction M n e e' p L' + ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
          fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p)) *
        ∑ k ∈ Finset.Ioc L' m, ENNReal.ofReal (Real.sqrt γ) *
          M.P.toMeasure.completion⁻[fun ω' ↦ ∫⁻ j', ENNReal.ofReal
            (matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' j') ^ 4)
              ∂Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) M.P.toMeasure |
            sigmaLE M L' Set.univ] ω ^ (1 / 4 : ℝ) ∂M.P.toMeasure.completion ≤
        ENNReal.ofReal (C * γ) * structureFunction M n e e' p L' := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨c₀, hc₀, hc₀1, H⟩ := (cellWeights_rootMoments hd hcstar hκ).exists_of_eventually hd
    hcstar.1 (Nat.le_add_left 1 _)
    ((one_shell_changes_b_of_weight d hd cstar hcstar κ hκ J j J₀ hJ hj hJ₀).mono
      fun _ H ↦ H Unit _)
  obtain ⟨C, hC, H⟩ := H ()
  refine ⟨C, c₀, hC, hc₀, hc₀1, fun c hc hcc ↦ (H c hc hcc).imp fun γ₀ ⟨hγ₀, hγ₀1, H⟩ ↦
    ⟨hγ₀, hγ₀1, ?_⟩⟩
  intro γ p hr M hM hR n e e' he he' r b hb hmono m L L' hm hL hL' hs i
  exact LocalStability.lintegral_add_cellAvg_mul_le hcstar ⟨hr.1, hr.2.1.trans hγ₀1⟩ M hM hR he he'
    hr.2.2.1 (hJ₀ ▸ hb) hmono hL' hs i (H γ p hr M hM hR n r b hb m L L' hm hL hL' hs i)

/-- Proposition 3.16(b) in the original admissible range. -/
theorem fo_oneShell_b (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    (J j J₀ : ℕ) (hJ : 1 ≤ J) (hj : 2 * J + 2 ≤ j) (hJ₀ : J₀ = j + J + 1) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
      ∫⁻ ω, (structureFunction M n e e' p L' + ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
          fun y ↦ vecNorm (obsGrand M hs e' y ω) ^ p)) *
        ∑ k ∈ Finset.Ioc L' m, ENNReal.ofReal (Real.sqrt γ) *
          M.P.toMeasure.completion⁻[fun ω' ↦ ∫⁻ j', ENNReal.ofReal
            (matrixOperatorNorm (coarseSlope M hs i ω' - resampledSlope M hs i k ω' j') ^ 4)
              ∂Measure.map (fun ω'' : ℤ → ShellField d ↦ ω'' k) M.P.toMeasure |
            sigmaLE M L' Set.univ] ω ^ (1 / 4 : ℝ) ∂M.P.toMeasure.completion ≤
        ENNReal.ofReal (C * γ) * structureFunction M n e e' p L' := by
  have H := one_shell_changes_b_of_one_le d hd cstar hcstar κ hκ J j J₀ hJ hj hJ₀
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

/-- Both clauses of the one-shell changes proposition. -/
theorem fo_oneShell_changes : AnomalousScaling.Interfaces.oneShellChangesStmt := by
  intro d hd cstar hcstar κ hκ
  obtain ⟨Jmin, HA⟩ := fo_oneShell_a d hd cstar hcstar κ hκ
  refine ⟨max Jmin 1, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  exact ⟨HA J j J₀ ((le_max_left _ _).trans hJ) hj hJ₀,
    fo_oneShell_b d hd cstar hcstar κ hκ J j J₀ ((le_max_right _ _).trans hJ) hj hJ₀⟩

end AnomalousScaling.FirstOrder
