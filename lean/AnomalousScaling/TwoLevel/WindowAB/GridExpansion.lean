module

public import AnomalousScaling.TwoLevel.WindowAB.ErrorExpansion
import AnomalousScaling.TwoLevel.WindowAB.CubicMaximum
import AnomalousScaling.Prelim.HomogDet.Besov

/-!
# The maximum comparison error over the window grid

AZ (09:285). The lattice is represented by the cell indices relative to the
domain centre, which is itself on the lattice at scale `c' - 2`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- A lattice of cells of scale `k` in a cube of scale `m ≥ k` has `3 ^ (d (m - k))` cells. -/
theorem ncard_cellIndex_eq_pow {k m : ℤ} (hkm : k ≤ m) :
    (cellIndex d k m).ncard = 3 ^ (d * (m - k).toNat) := by
  rw [ncard_cellIndex_eq hkm]
  have hscale : (originCube d m).scale = m := rfl
  rw [descendantsAtScale_eq_descendantsAtDepth (originCube d m) (hscale ▸ hkm),
    descendantsAtDepth_card, hscale, ← pow_mul]

/-- The window grid consists of the relative cell indices at scale `c' - 2`. -/
theorem two_window_grid_centre_mem_iff {z : Vec d} {k m : ℤ} {j : Fin d → ℤ} :
    (z + (3 : ℝ) ^ k • (fun a ↦ (j a : ℝ))) ∈ cube z m ↔ j ∈ cellIndex d k m := by
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem]
  change -z + (z + (3 : ℝ) ^ k • (fun a ↦ (j a : ℝ))) ∈ _ ↔ _
  rw [neg_add_cancel_left]
  rfl

/-- At each comparison scale, the maximum over the domain grid admits a single
rate-zero cubic expansion. The norm pays the logarithm of the grid cardinality
in the moment order. -/
theorem exists_two_window_grid_error_expansion (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) {s₀ cT Ct : ℝ} (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (hcT : cT ∈ Set.Ioc 0 1) (hCt : 1 ≤ Ct) :
    ∃ C c₀ : ℝ, 0 < C ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          let h := (blockLength κ γ).toNat
          let rs := rStar cT cstar γ h
          ∀ (V : Window d), (V.rot : Mat d) = 1 →
            ∀ (cV : ℤ) (T : Finset ℤ), IsRoot h Nstar V cV T →
              ∀ (z : Vec d) (i m : ℤ), V.scale ≤ i → i ≤ m →
                m ≤ V.scale + (Nstar : ℤ) * h →
                (∃ j : Fin d → ℤ, z = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (j a : ℝ)) →
                ∀ s ∈ Set.Icc s₀ (1 / 4), ∀ CX δcnt ε₀ : ℝ,
                  let k := V.scale - 2
                  let Y := fun ω ↦ ⨆ j : cellIndex d k m, ENNReal.ofReal
                    (cubeError M s (z + (3 : ℝ) ^ k • (fun a ↦ (j.1 a : ℝ))) i m ω)
                  ∃ E : RootExpansion M M.nu γ (fun l ↦ (Annealed.sigmaBar M l : ℝ))
                      CX δcnt ε₀ h T V cV s₀ rs (Fin 4) Y,
                    (∀ j, (E.index j).Admissible 3 0) ∧
                    ∀ q : ℝ, 1 ≤ q →
                      let r := max q (1 + (d : ℝ) * ((m : ℝ) - k) * Real.log 3)
                      r ≤ c₀ / (γ * (h : ℝ) ^ 2) →
                      E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                        ENNReal.ofReal (C * Real.sqrt (max p r * γ)) := by
  classical
  obtain ⟨A, c₀, hA, hc₀, HA⟩ := exists_two_window_error_expansion d hd hcstar hκ Nstar hs₀ hcT hCt
  let C := (4 * Real.exp 1) * A
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, c₀, hC, hc₀, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, HA⟩ := HA c hc
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ p hr M hM hrot h rs V hR cV T hroot z i m hi hm hspan hz s hs CX δcnt ε₀ k Y
  have hkm : k ≤ m := by dsimp only [k]; omega
  let S := (finite_cellIndex_of_le (d := d) hkm).toFinset
  have hS : (↑S : Set (Fin d → ℤ)) = cellIndex d k m := Set.Finite.coe_toFinset _
  let N := S.card
  have hN : N = 3 ^ (d * (m - k).toNat) := by
    rw [show N = S.card from rfl, ← Set.ncard_eq_toFinset_card _ (finite_cellIndex_of_le (d := d) hkm),
      ncard_cellIndex_eq_pow hkm]
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (by rw [hN]; positivity)
  let equiv := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let centre (j : Fin N) := z + (3 : ℝ) ^ k • (fun a ↦ ((equiv.symm j).1 a : ℝ))
  have hcent (j : Fin N) :
      ∃ j' : Fin d → ℤ, centre j = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (j' a : ℝ) := by
    obtain ⟨j₀, hj₀⟩ := hz
    refine ⟨j₀ + (equiv.symm j).1, ?_⟩
    ext a
    simp only [centre, hj₀, k, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, mul_add]
  let X (j : Fin N) (ω : ℤ → ShellField d) := ENNReal.ofReal (cubeError M s (centre j) i m ω)
  let cExp := rootCountExp M.nu (fun l ↦ (Annealed.sigmaBar M l : ℝ)) CX δcnt ε₀ h T V cV
  let error := rootError M.nu γ (fun l ↦ (Annealed.sigmaBar M l : ℝ)) V cV s₀ rs
  let radius := radiusProfile Ct p γ rs
  have HX (j : Fin N) :
      ∃ (ι : Type) (hι : Countable ι),
        let : Countable ι := hι
        ∃ E : Expansion ι (completedLaw M) (outsideSigma M V) cExp error (X j),
          (∀ a, (E.index a).rate = 0 ∧
            ∃ n ≤ 3, (E.index a).factors = List.replicate n ((.plus, true), 0)) ∧
          ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
            E.norm CX radius (ENNReal.ofReal q) ≤ ENNReal.ofReal (A * Real.sqrt (max p q * γ)) := by
    have hiSpan : i ≤ V.scale + (Nstar : ℤ) * h + 10 := by omega
    obtain ⟨ι, hι, E, hEd, hEn⟩ :=
      HA hr M hM hrot V hR cV T hroot (centre j) i m (hcent j) hi hiSpan hm s hs CX δcnt ε₀
    exact ⟨ι, hι, E, fun a ↦ ⟨Nat.eq_zero_of_le_zero (hEd a).1.2.1, (hEd a).2⟩, hEn⟩
  choose ι hι E hEd hEn using HX
  let : ∀ j, Countable (ι j) := hι
  obtain ⟨F, hF, hFn⟩ := exists_two_window_cubic_maximum (outsideSigma_le_completedSigma M V)
    hN1 X ((.plus, true) : RootAtom) E hEd
  have hYeq : (fun ω ↦ ⨆ j, X j ω) = Y := by
    funext ω
    apply le_antisymm
    · refine iSup_le fun j ↦ ?_
      have hj := (equiv.symm j).2
      have hj' : (equiv.symm j).1 ∈ cellIndex d k m := hS ▸ hj
      exact le_iSup_of_le (⟨(equiv.symm j).1, hj'⟩ : cellIndex d k m) le_rfl
    · refine iSup_le fun j ↦ ?_
      have hj : j.1 ∈ S := by
        change j.1 ∈ (↑S : Set (Fin d → ℤ))
        rw [hS]
        exact j.2
      refine le_iSup_of_le (equiv ⟨j.1, hj⟩) ?_
      simp only [X, centre, Equiv.symm_apply_apply, le_rfl]
  let F' : Expansion (Fin 4) (completedLaw M) (outsideSigma M V) cExp error Y :=
    ⟨F.coeff, F.measurable_coeff, F.index, hYeq ▸ F.dominates⟩
  refine ⟨F', fun j ↦ ?_, ?_⟩
  · change (F.index j).Admissible 3 0
    rw [hF]
    refine ⟨by simpa only [List.length_replicate] using Nat.le_of_lt_succ j.isLt, le_rfl, ?_⟩
    intro a ha
    exact (List.eq_of_mem_replicate ha ▸ rfl)
  intro q hq r hr
  have hcast : ((m - k).toNat : ℝ) = (m : ℝ) - k := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.2 hkm)
  have hlog : Real.log N = (d : ℝ) * ((m : ℝ) - k) * Real.log 3 := by
    rw [hN, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, hcast]
  have hFn' := hFn CX radius q hq
  rw [hlog] at hFn'
  have hrr : 1 ≤ r := hq.trans (le_max_left _ _)
  have hnorm := iSup_le fun j ↦ hEn j r ⟨hrr, hr⟩
  change F.norm CX radius (ENNReal.ofReal q) ≤ _
  refine hFn'.trans ((mul_le_mul' le_rfl hnorm).trans_eq ?_)
  rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [C]
  ring

end AnomalousScaling.TwoLevel
