module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Root.ExpB.CubeFamilies
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
import AnomalousScaling.Root.ExpA.Estimate
import AnomalousScaling.Root.ExpB.NearAbove
import AnomalousScaling.Root.ExpB.AboveExpansion
import AnomalousScaling.Root.ExpB.Range

/-! # The polynomial expansion of the near maximum at and above the root (07:338) -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal Pointwise

namespace AnomalousScaling.Root

/-- Each near cube at or above the root has bounded expansion norm by
part (a), and the maximum costs at most the sum of those norms. -/
theorem root_nearAbove_expansion_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (cT : ℝ) (hcT : cT ∈ Set.Ioc (0 : ℝ) 1) (Ct : ℝ) (hCt : 1 ≤ Ct) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ (γ p : ℝ), (γ, p) ∈ pressureRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
            ∀ (V : Window d) (cV : ℤ) (T : Finset ℤ),
              let h := (blockLength κ γ).toNat
              IsRoot h Nstar V cV T → ∀ (l L : ℤ), V.scale ≤ l →
                l ≤ V.scale + (Nstar : ℤ) * h + 9 → V.scale ≤ L →
                ∀ (S : Finset (Vec d)),
                  (∀ x ∈ S, l + 1 ≤ L - 1 ∧
                    ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (V.scale - 2) • fun i ↦ (z i : ℝ)) →
                  ∀ (CX δcnt ε₀ : ℝ),
                    let rs := rStar cT cstar γ h
                    let Y := fun ω ↦ (⨆ x : S,
                      rootInverseEllipticity M (V.rot : Mat d) x l (l + 1) L ω) ^ (1 / 2 : ℝ)
                    ∃ (ι : Type) (hι : Countable ι),
                      let : Countable ι := hι
                      ∃ E : RootExpansion M M.nu γ (fun k ↦ Annealed.sigmaBar M k)
                          CX δcnt ε₀ h T V cV s₀ rs ι Y,
                        (∀ j, (E.index j).rate = 0 ∧
                          ∃ n ≤ 3, (E.index j).factors = List.replicate n ((.plus, true), 0)) ∧
                        ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
                          E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                            ENNReal.ofReal ((S.card : ℝ) * C) := by
  obtain ⟨Chom, _, hA⟩ := root_expansion_a_pressure d hd cstar κ hcstar hκ
  obtain ⟨CA, c₀, hCA, hc₀, hA⟩ := hA Chom le_rfl Nstar s₀ hs₀ cT hcT Ct hCt
  obtain ⟨_, γS, _, hγS, hSigma⟩ := sigmaBar_root_bounds d hcstar.1
  refine ⟨2 + 4 * CA, c₀, by linarith only [hCA], hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γA, hγA, hA⟩ := hA c hc
  refine ⟨min γA γS, ⟨lt_min hγA.1 hγS, (min_le_left _ _).trans hγA.2⟩, ?_⟩
  intro γ p hr M hM hrot V cV T h hRoot l L hl hspan hL S hS CX δ ε rs Y
  have hγ := hr.1
  have hγmax := hr.2.1.trans ((min_le_left _ _).trans hγA.2)
  have hγ1 : γ ≤ 1 := hγmax.trans (by norm_num)
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hh₁ : (1 : ℝ) ≤ h := by
    have := Range.four_le_block_length hγ hγmax hκ.1 hh
    exact_mod_cast (show 1 ≤ h by omega)
  have hpγ := root_range_p_mul_gamma_le_of_one_le hr (hc.2.trans hc₀.2) hγ1 hh hh₁
  have hqγ {q : ℝ} (hq : q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2))) : max p q * γ ≤ 1 := by
    have hb : (0 : ℝ) < γ * (h : ℝ) ^ 2 := by positivity
    have h := (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right hγ.le (one_le_pow₀ hh₁)) (zero_le_one.trans hq.1)).trans
      ((le_div_iff₀ hb).1 hq.2)
    rw [max_mul_of_nonneg _ _ hγ.le]
    exact max_le hpγ (h.trans hc₀.2)
  have hrA : (γ, p) ∈ pressureRange κ c γA := ⟨hγ, hr.2.1.trans (min_le_left _ _), hr.2.2⟩
  have hCube := hA γ p hrA M hM hrot V cV T hRoot
  let R : Mat d := V.rot
  let prof := radiusProfile Ct p γ rs
  let cExp := rootCountExp M.nu (fun k ↦ Annealed.sigmaBar M k) CX δ ε h T V cV
  let error := rootError M.nu γ (fun k ↦ Annealed.sigmaBar M k) V cV s₀ rs
  let cubic (j : PureIndex RootAtom) : Prop :=
    j.rate = 0 ∧ ∃ n ≤ 3, j.factors = List.replicate n ((.plus, true), 0)
  have hcubic : cubic ⟨0, []⟩ := ⟨rfl, 0, by decide, rfl⟩
  let X (x : S) (ω : ℤ → ShellField d) :=
    ENNReal.ofReal (homogErrorS (1 / 8) R x (l + 1)
      (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu R x (l + 1) L ω)
      (Annealed.sigmaBar M (min (l + 1) L)))
  have hX (x : S) :
      ∃ (ι : Type) (hι : Countable ι),
        let : Countable ι := hι
        ∃ E : Algebra.Expansion ι (completedLaw M) (outsideSigma M V) cExp error (X x),
          (∀ j, cubic (E.index j)) ∧
          ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
            E.norm CX prof (ENNReal.ofReal q) ≤ ENNReal.ofReal (2 * CA) := by
    obtain ⟨hcut, hgrid⟩ := hS x x.property
    have hs : (1 / 8 : ℝ) ∈ Set.Icc s₀ (1 / 4) :=
      ⟨hs₀.2.trans (by norm_num), by norm_num⟩
    have hi : l + 1 ≤ V.scale + (Nstar : ℤ) * h + 10 := by omega
    obtain ⟨ι, hι, E, hE, _, hn⟩ := hCube x (l + 1) L hgrid (by omega) hi hL
      (1 / 8) hs CX δ ε 3 0 (by decide)
    refine ⟨ι, hι, E, fun j ↦ (hE j).2, ?_⟩
    intro q hq
    have hGap : ((↑(l + 1) : ℝ) - L) ≤ 0 := by
      exact_mod_cast (show l + 1 - L ≤ 0 by omega)
    have hb := hn q hq
    dsimp only at hb
    rw [max_eq_left hGap, mul_zero, Real.rpow_zero, add_zero, one_mul] at hb
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ CA * 1 * (1 + 1) := mul_le_mul
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.2 (hqγ hq)) (zero_le_one.trans hCA))
        (add_le_add_right (Real.sqrt_le_one.2 hγ1) 1) (by positivity) (by positivity)
      _ = _ := by ring
  choose ι hι E hE hEn using hX
  let : ∀ i, Countable (ι i) := hι
  let Z (x : S) (ω : ℤ → ShellField d) :=
    rootInverseEllipticity M R x l (l + 1) L ω ^ (1 / 2 : ℝ)
  have hZ (x : S) (ω : ℤ → ShellField d) : Z x ω ≤ 2 + 2 * X x ω := by
    have hσ := (hSigma M hM.2.1 (hM.1.symm ▸ hr.2.1.trans (min_le_right _ _)) l (l + 1) (by omega)).2.1
    have hle : l + 1 ≤ L := ((hS x x.property).1).trans (by omega)
    simpa only [Z, X, rootInverseEllipticity, min_eq_left hle] using
      root_inverseEllipticity_sqrt_le_error M V.rot.2 x l L hσ ω
  obtain ⟨F, hF, hn⟩ := Expansion.exists_affine_iSup (outsideSigma_le_completedSigma M V)
    E 2 2 hZ cubic hcubic hE
  have hYeq : Y = fun ω ↦ ⨆ x, Z x ω := by
    funext ω
    change (⨆ x : S, rootInverseEllipticity M R x l (l + 1) L ω) ^ (1 / 2 : ℝ) = _
    rw [← ENNReal.orderIsoRpow_apply (1 / 2) (by norm_num),
      (ENNReal.orderIsoRpow (1 / 2) (by norm_num)).map_iSup]
    rfl
  let F' : Algebra.Expansion _ (completedLaw M) (outsideSigma M V) cExp error Y :=
    ⟨F.coeff, F.measurable_coeff, F.index, by rw [hYeq]; exact F.dominates⟩
  refine ⟨_, inferInstance, F', hF, ?_⟩
  intro q hq
  change F.norm CX prof (ENNReal.ofReal q) ≤ _
  refine (hn CX prof q (zero_lt_one.trans_le hq.1)).trans ?_
  calc
    _ ≤ ∑ _x : S, ENNReal.ofReal (2 + 4 * CA) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      refine (add_le_add_right (mul_le_mul_right (hEn x q hq) 2) 2).trans_eq ?_
      have he : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat (n := 2)).symm
      rw [he, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
      congr 1
      ring
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- The order-two specialization, in the range of AZ Definition 3.1. -/
theorem root_nearAbove_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (cT : ℝ) (hcT : cT ∈ Set.Ioc (0 : ℝ) 1) (Ct : ℝ) (hCt : 1 ≤ Ct) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ (γ p : ℝ), (γ, p) ∈ admissibleRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
            ∀ (V : Window d) (cV : ℤ) (T : Finset ℤ),
              let h := (blockLength κ γ).toNat
              IsRoot h Nstar V cV T → ∀ (l L : ℤ), V.scale ≤ l →
                l ≤ V.scale + (Nstar : ℤ) * h + 9 → V.scale ≤ L →
                ∀ (S : Finset (Vec d)),
                  (∀ x ∈ S, l + 1 ≤ L - 1 ∧
                    ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (V.scale - 2) • fun i ↦ (z i : ℝ)) →
                  ∀ (CX δcnt ε₀ : ℝ),
                    let rs := rStar cT cstar γ h
                    let Y := fun ω ↦ (⨆ x : S,
                      rootInverseEllipticity M (V.rot : Mat d) x l (l + 1) L ω) ^ (1 / 2 : ℝ)
                    ∃ (ι : Type) (hι : Countable ι),
                      let : Countable ι := hι
                      ∃ E : RootExpansion M M.nu γ (fun k ↦ Annealed.sigmaBar M k)
                          CX δcnt ε₀ h T V cV s₀ rs ι Y,
                        (∀ j, (E.index j).rate = 0 ∧
                          ∃ n ≤ 3, (E.index j).factors = List.replicate n ((.plus, true), 0)) ∧
                        ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
                          E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                            ENNReal.ofReal ((S.card : ℝ) * C) := by
  have H := root_nearAbove_expansion_of_one_le d hd cstar κ hcstar hκ Nstar s₀ hs₀ cT hcT Ct hCt
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.Root
