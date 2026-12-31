module

public import AnomalousScaling.FirstOrder.OneShell5.Maximum
public import AnomalousScaling.FirstOrder.OneShell5.GridData
import AnomalousScaling.SecondOrder.Slopes.Data
import AnomalousScaling.Prelim.HomogDet.Besov

/-!
# An expansion on the enclosing grid

Use the same grid in the original configuration and both replacements, at
each of the two cutoffs. The log of its cardinality is bounded by a constant
times the number of scales from the root to the top cube.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- The enclosing-grid maximum of the cutoff errors admits the same four
monomials, at a logarithmically enlarged moment order. -/
theorem exists_oneShell_grid_max_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) {s₀ cT Ct : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) :
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
        ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          let h := (blockLength κ γ).toNat
          let rs := rStar cT cstar γ h
          ∀ (V : Window d), (V.rot : Mat d) = 1 →
            ∀ (T : Finset ℤ), IsRoot h Nstar V V.scale T →
              ∀ (k L m : ℤ), V.scale < k →
                V.scale ≤ L → L ≤ m → m ≤ V.scale + (Nstar : ℤ) * h →
                ∀ t ∈ Set.Icc s₀ (1 / 4), ∀ CX δcnt ε₀ : ℝ,
                  let ν := Measure.map (fun ω : ℤ → ShellField d ↦ ω k) M.P.toMeasure
                  let Y := oneShellGridMax M t (sigmaBar M V.scale) V.scale L m k
                  ∃ E : CopyExpansion M (ν.prod ν) M.nu γ (sigmaBar M) CX δcnt ε₀ h T V V.scale s₀ rs (Fin 4) Y,
                    (∀ j, (E.index j).Admissible 3 0) ∧
                    ∀ q : ℝ, 1 ≤ q →
                      let r := max q (1 + Real.log 6 + ((m : ℝ) - V.scale + 1) +
                        d * ((m : ℝ) - V.scale + 2) * Real.log 3)
                      r ≤ c₀ / (γ * (h : ℝ) ^ 2) →
                      E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                        ENNReal.ofReal (C * Real.sqrt (max p r * γ)) := by
  classical
  obtain ⟨C, c₀, hC, hc₀, H⟩ :=
    exists_oneShell_error_max_expansion d hd hcstar hκ Nstar hs₀ hcT hCt
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hR h rs V hV T hroot k L m hk hL hLm hm t ht CX δcnt ε₀ ν Y
  have hvm := hL.trans hLm
  have hgrid : V.scale - 2 ≤ m := by omega
  let I := (Fin 3 × Fin 2) × (Finset.Icc V.scale m) × cellIndex d (V.scale - 2) m
  let : Fintype (cellIndex d (V.scale - 2) m) := (finite_cellIndex_of_le hgrid).fintype
  let : Fintype I := inferInstanceAs (Fintype ((Fin 3 × Fin 2) ×
    (Finset.Icc V.scale m) × cellIndex d (V.scale - 2) m))
  let N := Fintype.card I
  let e := Fintype.equivFin I
  have hI : Nonempty I := ⟨((0, 0), ⟨m, Finset.mem_Icc.2 ⟨hvm, le_rfl⟩⟩,
    ⟨0, AnomalousScaling.SecondOrder.so_zero_mem_cellIndex _ _⟩)⟩
  have hN : 1 ≤ N := Fintype.card_pos
  let x (j : Fin N) := latticePt (V.scale - 2) (e.symm j).2.2.1
  let i (j : Fin N) := (e.symm j).2.1.1
  let L₁ (j : Fin N) := (![m, L] : Fin 2 → ℤ) (e.symm j).1.2
  let a (j : Fin N) := (e.symm j).1.1
  have hx (j : Fin N) : ∃ z : Fin d → ℤ, x j = (3 : ℝ) ^ (V.scale - 2) • fun b ↦ (z b : ℝ) :=
    ⟨(e.symm j).2.2.1, rfl⟩
  have hi (j : Fin N) : i j ∈ Set.Icc V.scale (V.scale + (Nstar : ℤ) * h) := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 (e.symm j).2.1.2
    exact ⟨h₁, h₂.trans hm⟩
  have hL₁ (j : Fin N) : L₁ j ∈ Set.Icc V.scale (V.scale + (Nstar : ℤ) * h) := by
    have H (b : Fin 2) : (![m, L] : Fin 2 → ℤ) b ∈ Set.Icc V.scale (V.scale + (Nstar : ℤ) * h) := by
      fin_cases b
      · exact ⟨hvm, hm⟩
      · exact ⟨hL, hLm.trans hm⟩
    exact H _
  obtain ⟨E, hE, hnorm⟩ := H hr M hM hR V hV T hroot k hk N hN x i L₁ a hx hi hL₁ t ht CX δcnt ε₀
  have hp (z : (ℤ → ShellField d) × ShellField d × ShellField d) :
      (⨆ j : Fin N, ENNReal.ofReal (foError t (sigmaBar M V.scale) (x j) (i j)
        (coeffField M.nu (L₁ j) (fun u ↦ oneShellBandCopies k (a j, u) z)).toFun)) = Y z := by
    apply le_antisymm
    · exact iSup_le fun j ↦ le_iSup_of_le (e.symm j) le_rfl
    · refine iSup_le fun j ↦ le_iSup_of_le (e j) ?_
      simp only [x, i, L₁, a, Equiv.symm_apply_apply, le_rfl]
  have hcopy (z : (ℤ → ShellField d) × ShellField d × ShellField d) (a : Fin 3) :
      (![Prod.fst, fun w ↦ Function.update w.1 k w.2.1, fun w ↦ Function.update w.1 k w.2.2] a z) =
        fun u ↦ oneShellBandCopies k (a, u) z := by
    fin_cases a <;> rfl
  let F : CopyExpansion M (ν.prod ν) M.nu γ (sigmaBar M) CX δcnt ε₀ h T V V.scale s₀ rs (Fin 4) Y :=
    ⟨E.coeff, E.measurable_coeff, E.index, E.dominates.mono fun z hz ↦ (hp z).symm.trans_le (by simpa only [hcopy] using hz)⟩
  refine ⟨F, hE, ?_⟩
  intro q hq r hqmax
  have hcell : Fintype.card (cellIndex d (V.scale - 2) m) =
      3 ^ (d * (m - (V.scale - 2)).toNat) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_cellIndex_eq hgrid,
      descendantsAtScale_eq_descendantsAtDepth _ hgrid, descendantsAtDepth_card, ← pow_mul]
    rfl
  have hsc : ((Finset.Icc V.scale m).card : ℝ) = (m : ℝ) - V.scale + 1 := by
    rw [Int.card_Icc]
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m + 1 - V.scale) |>.trans
      (show m + 1 - V.scale = m - V.scale + 1 by ring)
  have hn : (N : ℝ) = 6 * ((m : ℝ) - V.scale + 1) *
      (3 : ℝ) ^ (d * (m - (V.scale - 2)).toNat : ℕ) := by
    dsimp only [N, I]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, hcell]
    simp only [Nat.cast_mul, Nat.cast_pow, hsc]
    ring
  have hnat : ((m - (V.scale - 2)).toNat : ℝ) = (m : ℝ) - V.scale + 2 := by
    exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.2 hgrid)).trans
      (show m - (V.scale - 2) = m - V.scale + 2 by ring)
  have hlog : Real.log N ≤ Real.log 6 + ((m : ℝ) - V.scale + 1) +
      d * ((m : ℝ) - V.scale + 2) * Real.log 3 := by
    have hs : (0 : ℝ) < (m : ℝ) - V.scale + 1 := by
      have h := (show (V.scale : ℝ) ≤ m by exact_mod_cast hvm)
      linarith only [h]
    rw [hn, Real.log_mul (mul_ne_zero (by norm_num) hs.ne') (by positivity),
      Real.log_mul (by norm_num) hs.ne', Real.log_pow, Nat.cast_mul, hnat]
    linarith only [Real.log_le_sub_one_of_pos hs]
  have hr' : max q (1 + Real.log N) ≤ r :=
    max_le_max le_rfl (by linarith only [hlog])
  exact (hnorm q hq (hr'.trans hqmax)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (max_le_max le_rfl hr') hr.1.le))
    (zero_le_one.trans hC)))

end AnomalousScaling.FirstOrder
