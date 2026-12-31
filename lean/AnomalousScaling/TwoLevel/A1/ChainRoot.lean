module

public import AnomalousScaling.Interfaces.ChainDefs
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.TwoLevel.A1.ChainAdmissible
public import AnomalousScaling.TwoLevel.A1.ChainMajorant
import AnomalousScaling.TwoLevel.A1.ChainCost
import AnomalousScaling.TwoLevel.A1.ChainErrors
import AnomalousScaling.TwoLevel.A1.ChainRange
import AnomalousScaling.TwoLevel.A1.FreshExpansion
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Root.CountBC.Range

/-!
# Admissibility of the parent-to-child chain

The errors have cubic expansions and the shell multipliers belong to
the outside σ-algebra. The two window variables are used at their
respective root scales, as in AZ 09:434.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Interfaces
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

private theorem parentChain_toReal_order {a : ℝ} {q : ℝ≥0∞}
    (hq : q ∈ Set.Icc 1 (ENNReal.ofReal a)) :
    q = ENNReal.ofReal q.toReal ∧ q.toReal ∈ Set.Icc 1 a := by
  have htop : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq.2
  have hq1 : 1 ≤ q.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono htop hq.1
  have ha : 0 ≤ a := by
    have := ENNReal.one_le_ofReal.1 (hq.1.trans hq.2)
    linarith
  exact ⟨(ENNReal.ofReal_toReal htop).symm, hq1,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hq.2).trans_eq (ENNReal.toReal_ofReal ha)⟩

private theorem parentChain_order_mul {Q p : ℝ} (a : ℕ) :
    (a : ℝ≥0∞) * ENNReal.ofReal (Q * p) = ENNReal.ofReal ((a : ℝ) * Q * p) := by
  rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg a), ENNReal.ofReal_natCast]

private theorem parentChain_norm_max {C Q γ p q : ℝ}
    (hC : 0 ≤ C) (hQ : 1 ≤ Q) (hγ : 0 ≤ γ) (hp : 0 ≤ p) (hq : q ≤ 8 * Q * p) :
    C * Real.sqrt (max p q * γ) ≤ (C * Real.sqrt (8 * Q)) * Real.sqrt (p * γ) := by
  have hmax : max p q ≤ 8 * Q * p := max_le
    (le_mul_of_one_le_left hp (by linarith)) hq
  calc
    _ ≤ C * Real.sqrt (8 * Q * p * γ) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hmax hγ)) hC
    _ = _ := by
      rw [mul_assoc (8 * Q), Real.sqrt_mul (by positivity)]
      ring

/-- Each cut-dependent chain has an expansion of rate zero and degree
at most six above the window expansion degree. Its norm is controlled
by a fixed polynomial of the common deterministic constant. -/
theorem exists_parentChain_rootExpansion_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (J₀ Nstar : ℕ) {s s₀ cT Ct Q : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (hs : s / 8 ∈ Set.Icc s₀ (1 / 16)) (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) (hQ : 1 ≤ Q) :
    ∃ K c₀ : ℝ, 1 ≤ K ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
      ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      let h := (blockLength κ γ).toNat
      let rs := rStar cT cstar γ h
      ∀ (V : Window d), (V.rot : Mat d) = 1 →
      ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T →
      ∀ (x y : Vec d) (L m : ℤ), V.scale ≤ L → L ≤ m →
        m - V.scale ≤ (Nstar : ℤ) * h → m - L ≤ (J₀ : ℤ) * h →
        (∃ j : Fin d → ℤ, x = latticePt (V.scale - 2) j) →
        (∃ j : Fin d → ℤ, y = latticePt (V.scale - 2) j) →
      ∀ (CX δcnt ε₀ Cw C : ℝ) (Dw : ℕ), K ≤ C → Cw ≤ C →
      ∀ Y0 Yn : (ℤ → ShellField d) → ℝ≥0∞,
        IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p Dw 0 Y0 (orderBound (4 * Q) p Cw) →
        IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p Dw 0 Yn
          (orderBound (4 * Q) p (Cw * h * Real.sqrt (γ * (p + h)))) →
      ∃ (ι : Type) (hι : Countable ι),
        let : Countable ι := hι
        ∃ E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι
            (parentChainWindowSum M s (C * Real.sqrt γ) (3 * γ ^ (-(1 / 128 : ℝ))) x y L m Y0 Yn),
          (∀ i, (E.index i).Admissible (Dw + 6) 0) ∧
          ∀ q ∈ Set.Icc 1 (ENNReal.ofReal (Q * p)),
            E.norm CX (radiusProfile Ct p M.gamma rs) q ≤ ENNReal.ofReal
              ((C ^ 3 + 6 * C ^ 5 * (1 + C ^ 2) + 2 * Nstar * C ^ 3) * Real.sqrt (p * γ)) := by
  obtain ⟨CE, c₀, δ, hCE, hc₀, hδ, HE⟩ :=
    exists_parentChain_error_expansion d hd hcstar hκ Nstar hs₀ hs hcT hCt
  obtain ⟨CW, hCW, HP⟩ := exists_parentChain_weight_sum hδ Nstar
  obtain ⟨CS, hCS, HS⟩ := exists_eLpNorm_parentChainShellSum_le d J₀ Nstar hQ
  obtain ⟨γS, hγS, Hrange⟩ := exists_parentChain_smallness hκ.1
    (show 0 < 8 * Q by linarith) hc₀.1
  let K := max CW (max CS (CE * Real.sqrt (8 * Q)))
  refine ⟨K, c₀, hCW.trans (le_max_left _ _), hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γE, hγE, HE⟩ := HE c hc
  let γ₀ := min γE γS
  refine ⟨γ₀, ⟨lt_min hγE.1 hγS.1, (min_le_left _ _).trans hγE.2⟩, ?_⟩
  intro γ p hr M hM hrot h rs V hV cV T hv x y L m hVL hLm hN hJ hx hy CX δcnt ε₀ Cw C Dw hKC hCw Y0 Yn hY0 hYn
  have hToNat : (h : ℤ) = blockLength κ γ := by
    exact Int.toNat_of_nonneg (by unfold blockLength; exact Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hrE : (γ, p) ∈ admissibleRange κ c γE :=
    ⟨hr.1, hr.2.1.trans (min_le_left _ _), hr.2.2⟩
  have hrS : (γ, p) ∈ admissibleRange κ c γS :=
    ⟨hr.1, hr.2.1.trans (min_le_right _ _), hr.2.2⟩
  have hc' : c ∈ Set.Ioc 0 1 := ⟨hc.1, hc.2.trans hc₀.2⟩
  obtain ⟨hh, hSmall, hOrd, hFloor⟩ := Hrange hrS hc' h hToNat
  have hp := hr.2.2.1
  have hp0 : 0 ≤ p := by linarith
  have hγ := hr.1
  have hγ1 : γ ≤ 1 := hrE.2.1.trans (hγE.2.trans (by norm_num))
  have hpγ : p * γ ≤ 1 := (Root.count_gamma_mul_p_le hr hc.1.le hc'.2 hToNat (by omega)).trans
    (Real.sqrt_le_one.2 hγ1)
  have hC : 1 ≤ C := hCW.trans ((le_max_left _ _).trans hKC)
  have hCS' : CS ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans hKC)
  have hCE' : CE * Real.sqrt (8 * Q) ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans hKC)
  have hSpan : m - L ≤ (Nstar : ℤ) * h := by omega
  let J := Finset.Ioc L m
  let P (j : ℤ) : ℝ := let t : ℝ := ((j - L : ℤ) : ℝ)
    (1 + t) * (3 : ℝ) ^ (-δ * t) + Real.sqrt γ
  have hP (j : ℤ) (hj : j ∈ J) : 0 ≤ P j := by
    have ht : 0 ≤ ((j - L : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.2 (Finset.mem_Ioc.1 hj).1.le
    dsimp [P]
    positivity
  have hcard : J.card ≤ Nstar * h := by
    rw [show J.card = (m - L).toNat from Int.card_Ioc L m]
    exact_mod_cast (show ((m - L).toNat : ℤ) ≤ (Nstar : ℤ) * h by
      rwa [Int.toNat_of_nonneg (sub_nonneg.2 hLm)])
  have hPsum : ∑ j ∈ J, P j ≤ C := by
    have hp := (HP hFloor L m hLm hSpan).trans ((le_max_left _ _).trans hKC)
    simpa only [P, J, neg_mul] using hp
  let Y (r : ℝ) (j : ℤ) (ω : ℤ → ShellField d) :=
    ENNReal.ofReal (cubeError M r (parentChainCentre x y m j) j L ω)
  let X := parentChainShellSum M.gamma x y L m
  have hX (j : ℤ) : Measurable[sigmaIoc M L m] (X j) :=
    measurable_parentChainShellSum M.gamma x y L m j
      (fun _ hk ↦ Block.blk_measurable_shell M (Finset.mem_Ioc.1 hk))
  have hXm (j : ℤ) : Measurable (X j) :=
    measurable_parentChainShellSum M.gamma x y L m j (fun k _ ↦ measurable_pi_apply k)
  let R := ENNReal.ofReal (Q * p)
  have hS (j : ℤ) (hj : j ∈ J) (q : ℝ≥0∞) (hq : q ∈ Set.Icc 1 (2 * R)) :
      eLpNorm (X j) q (completedLaw M) ≤ ENNReal.ofReal (C * h * Real.sqrt (p + h)) := by
    rw [show 2 * R = ENNReal.ofReal (2 * Q * p) from parentChain_order_mul 2] at hq
    obtain ⟨he, hqr⟩ := parentChain_toReal_order hq
    rw [eLpNorm_completedLaw M (hXm j).aemeasurable, he]
    refine (HS M x y L m j h (by omega) hLm hJ (Finset.mem_Ioc.1 hj).1
      (Finset.mem_Ioc.1 hj).2 hSpan p q.toReal (by linarith) hqr).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCS' (Nat.cast_nonneg _))
      (Real.sqrt_nonneg _)
  have hError (j : ℤ) (hj : j ∈ J) (r : ℝ) (hr : r ∈ Set.Icc (s / 8) (1 / 16)) :
      ∃ (ι : Type) (hi : Countable ι),
        let : Countable ι := hi
        ∃ E : RootExpansion M M.nu γ (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι (Y r j),
          (∀ a, (E.index a).Admissible 3 0) ∧
          ∀ q ∈ Set.Icc 1 (8 * R), E.norm CX (radiusProfile Ct p γ rs) q ≤
            ENNReal.ofReal (C * Real.sqrt (p * γ) * P j) := by
    have hxy : ∃ t : Fin d → ℤ, parentChainCentre x y m j = latticePt (V.scale - 2) t := by
      unfold parentChainCentre
      split <;> assumption
    have hjm := (Finset.mem_Ioc.1 hj).2
    have hjspan : j ≤ V.scale + (Nstar : ℤ) * h + 10 := by omega
    obtain ⟨ι, hi, E, hE, hEn⟩ := HE hrE M hM hrot V hV cV T hv
      (parentChainCentre x y m j) j L hxy hVL (Finset.mem_Ioc.1 hj).1 hjspan r hr CX δcnt ε₀
    let : Countable ι := hi
    refine ⟨ι, hi, E, hE, fun q hq ↦ ?_⟩
    rw [show 8 * R = ENNReal.ofReal (8 * Q * p) from parentChain_order_mul 8] at hq
    obtain ⟨he, hqr⟩ := parentChain_toReal_order hq
    have hqE : q.toReal ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)) := ⟨hqr.1, hqr.2.trans hOrd⟩
    rw [he]
    refine (hEn q.toReal hqE).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ (hP j hj)))
    exact (parentChain_norm_max (zero_le_one.trans hCE) hQ hγ.le hp0 hqr.2).trans
      (mul_le_mul_of_nonneg_right hCE' (Real.sqrt_nonneg _))
  obtain ⟨_, ι₀, hi₀, E₀, hE₀, -, hE₀n⟩ := hY0
  obtain ⟨_, ιν, hiν, En, hEn, -, hEnn⟩ := hYn
  let : Countable ι₀ := hi₀
  let : Countable ιν := hiν
  have hW (q : ℝ≥0∞) (hq : q ∈ Set.Icc 1 (4 * R)) :
      E₀.norm CX (radiusProfile Ct p M.gamma rs) q ≤ ENNReal.ofReal C ∧
      En.norm CX (radiusProfile Ct p M.gamma rs) q ≤
        ENNReal.ofReal (C * h * Real.sqrt (γ * (p + h))) := by
    rw [show 4 * R = ENNReal.ofReal (4 * Q * p) from parentChain_order_mul 4] at hq
    exact ⟨((hE₀n q).trans_eq (ite_eq_left hq)).trans (ENNReal.ofReal_le_ofReal hCw),
      ((hEnn q).trans_eq (ite_eq_left hq)).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCw (Nat.cast_nonneg _))
          (Real.sqrt_nonneg _)))⟩
  have hBoth (j : ℤ) (hj : j ∈ J) :
      ∃ (ι₁ ι₂ : Type) (hi₁ : Countable ι₁) (hi₂ : Countable ι₂),
        let : Countable ι₁ := hi₁
        let : Countable ι₂ := hi₂
        ∃ (E₁ : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι₁ (Y (1 / 16) j))
          (E₂ : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι₂ (Y (s / 8) j)),
          (∀ a, (E₁.index a).Admissible 3 0) ∧ (∀ a, (E₂.index a).Admissible 3 0) ∧
          ∀ q ∈ Set.Icc 1 (8 * R),
            E₁.norm CX (radiusProfile Ct p M.gamma rs) q ≤ ENNReal.ofReal (C * Real.sqrt (p * γ) * P j) ∧
            E₂.norm CX (radiusProfile Ct p M.gamma rs) q ≤ ENNReal.ofReal (C * Real.sqrt (p * γ) * P j) := by
    rw [hM.1]
    obtain ⟨ι₁, hi₁, E₁, hE₁, hN₁⟩ := hError j hj (1 / 16) ⟨hs.2, le_rfl⟩
    obtain ⟨ι₂, hi₂, E₂, hE₂, hN₂⟩ := hError j hj (s / 8) ⟨le_rfl, hs.2⟩
    let : Countable ι₁ := hi₁
    let : Countable ι₂ := hi₂
    exact ⟨ι₁, ι₂, hi₁, hi₂, E₁, E₂, hE₁, hE₂, fun q hq ↦ ⟨hN₁ q hq, hN₂ q hq⟩⟩
  have htop : R ≠ ⊤ := ENNReal.ofReal_ne_top
  exact exists_parentChain_expansion_le (outsideSigma_le_completedSigma M V) J (Y (1 / 16)) (Y (s / 8)) X
    (fun j _ ↦ (hX j).mono (sigmaIoc_le_outsideSigma M V hVL) le_rfl)
    E₀ En hE₀ hEn hC hγ hγ1 hp hpγ hh hcard hSmall P hP hPsum CX
    (radiusProfile Ct p M.gamma rs) htop hBoth hW hS

end AnomalousScaling.TwoLevel
