module

public import AnomalousScaling.Root.Defs.Expansion

/-!
# Locality of counts along chains

The outside σ-algebras in AZ, sections/07-root.tex:443, and the change
of marked scales in sections/09-two-levels.tex:460.
-/

public section

open MeasureTheory Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.Root

/-- A child with a smaller scale and a nested near region has a larger outside σ-algebra. -/
theorem outsideSigma_le_of_nbhd_subset {d : ℕ} (M : ABKModel d) {V W : Window d}
    (hscale : W.scale ≤ V.scale) (hnear : W.nbhd (rho2 d) ⊆ V.nbhd (rho2 d)) :
    outsideSigma M V ≤ outsideSigma M W := by
  have hfar : (closure (V.nbhd (rho2 d)))ᶜ ⊆ (closure (W.nbhd (rho2 d)))ᶜ :=
    Set.compl_subset_compl.2 (closure_mono hnear)
  have hGT : sigmaGT M V.scale ≤ sigmaGT M W.scale := by
    unfold sigmaGT completion
    refine sup_le_sup_right (iSup₂_le fun k hk ↦ ?_) _
    exact le_iSup_of_le k (le_iSup_of_le (hscale.trans_lt hk) le_rfl)
  have hnull : MeasurableSpace.generateFrom {s | M.P.toMeasure s = 0} ≤ sigmaGT M W.scale :=
    le_sup_right (α := MeasurableSpace (ℤ → ShellField d))
  refine sup_le (hGT.trans le_sup_left) ?_
  unfold sigmaLE completion
  refine sup_le (iSup₂_le fun k _ ↦ iSup₂_le fun x hx ↦ ?_) (hnull.trans le_sup_left)
  rcases le_or_gt k W.scale with hk | hk
  · refine le_trans ?_ (le_sup_right (a := sigmaGT M W.scale))
    refine le_trans ?_ le_sup_left
    exact le_iSup_of_le k (le_iSup_of_le hk (le_iSup_of_le x (le_iSup_of_le (hfar hx) le_rfl)))
  · refine le_trans ?_ le_sup_left
    unfold sigmaGT completion
    refine le_trans ?_ le_sup_left
    refine le_iSup_of_le k (le_iSup_of_le hk ?_)
    rw [show (fun ω : ℤ → ShellField d ↦ ω k x) = (fun j : ShellField d ↦ j x) ∘ (· k) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (ShellField.measurable_eval x).comap_le

/-- The marked scales below the terminal scale and the chain scales can
be joined at their common terminal scale. -/
theorem isMarkedScales_splice {h : ℕ} {T S : Finset ℤ} {c : ℤ}
    (hT : IsMarkedScales h T) (hS : IsMarkedScales h S)
    (hcT : c ∈ T) (hcS : c ∈ S) (hsc : ∀ l ∈ S, c ≤ l) :
    IsMarkedScales h (T.filter (· ≤ c) ∪ S) := by
  have hcross {i j : ℤ} (hi : i ∈ T) (hic : i ≤ c) (hj : j ∈ S) (hij : i ≠ j) :
      (h : ℤ) ≤ |i - j| := by
    by_cases hjc : j = c
    · subst j
      exact hT i hi c hcT hij
    · have hcle := hsc j hj
      refine (hS c hcS j hj (fun he ↦ hjc he.symm)).trans ?_
      rw [abs_of_nonpos (by omega : c - j ≤ 0), abs_of_nonpos (by omega : i - j ≤ 0)]
      omega
  intro i hi j hj hij
  simp only [Finset.mem_union, Finset.mem_filter] at hi hj
  rcases hi with ⟨hi, hic⟩ | hi <;> rcases hj with ⟨hj, hjc⟩ | hj
  · exact hT i hi j hj hij
  · exact hcross hi hic hj hij
  · rw [abs_sub_comm]
    exact hcross hj hjc hi hij.symm
  · exact hS i hi j hj hij

/-- The factor consumed at the terminal root only uses marked scales up to that root. -/
theorem rootCountExp_splice {d : ℕ} [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ)
    (CX δcnt ε₀ : ℝ) (h : ℕ) (T S : Finset ℤ) (V : Window d) (cV : ℤ)
    (hS : ∀ l ∈ S, V.scale ≤ l) (hV : V.scale ∈ T) :
    rootCountExp ν σbar CX δcnt ε₀ h (T.filter (· ≤ V.scale) ∪ S) V cV =
      rootCountExp ν σbar CX δcnt ε₀ h T V cV := by
  classical
  funext ω
  unfold rootCountExp
  congr 1
  rw [← windowCount_filter ν σbar δcnt ε₀ h (T.filter (· ≤ V.scale) ∪ S) V cV,
    ← windowCount_filter ν σbar δcnt ε₀ h T V cV]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_union]
  refine ⟨?_, fun hl ↦ ⟨Or.inl hl, hl.2⟩⟩
  rintro ⟨hl | hl, hle⟩
  · exact hl
  · exact ⟨le_antisymm hle (hS l hl) ▸ hV, hle⟩

end AnomalousScaling.Root
