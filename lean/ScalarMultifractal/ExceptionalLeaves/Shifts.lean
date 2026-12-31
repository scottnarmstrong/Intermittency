module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import ScalarMultifractal.WeightedRecursion.Defs
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Split.Start.Geom
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.ExceptionalLeaves.BottomCount
import ScalarMultifractal.ExceptionalLeaves.ErrorCount
import ScalarMultifractal.ExceptionalLeaves.Interior
import ScalarMultifractal.ExceptionalLeaves.UpperShells

/-! # The failures of the four conditions for the shifts (Lemma 5.6)

Source: `sections/05-dimension.tex:238-262`. The counts of the preceding files are applied to the
scales `l'^ι_j`, `1 ≤ j ≤ K - 2`. For the conditions (i), (iii), (iv) the shift `ι` is fixed. For the
condition (ii) the scales of all the shifts are counted together. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open ScalarMultifractal.Dimension.Local ScalarMultifractal.WeightedRecursion
open scoped ENNReal

namespace ScalarMultifractal.ExceptionalLeaves

variable {d : ℕ}

/-- `l'^ι_j` in terms of the lowest scale. -/
private theorem innerScale_eq (n0 : ℤ) (b Mb ι : ℕ) {j k : ℕ} :
    innerScale n0 b Mb ι j = innerScale n0 b Mb ι (j + k) + k * Mb := by
  simp only [innerScale, outerScale]
  push_cast
  ring

private theorem innerScale_anti (n0 : ℤ) (b Mb ι : ℕ) : Antitone (innerScale n0 b Mb ι) :=
  fun i j h ↦ by
    have := outerScale_anti n0 Mb ι h
    simp only [innerScale]
    lia

/-- `-N ≤ l'^ι_j` for `j ≤ K - 2`. -/
private theorem neg_le_innerScale (n0 : ℤ) {b Mb ι j K : ℕ} (hb : b + 2 ≤ Mb) (hι : ι < Mb)
    (hj : j + 2 ≤ K) : -(n0 + K * Mb) + (b : ℤ) + 1 ≤ innerScale n0 b Mb ι j + b := by
  have h := mul_le_mul_of_nonneg_right (Int.ofNat_le.2 hj) (Int.natCast_nonneg Mb)
  simp only [innerScale, outerScale]
  push_cast at h ⊢
  lia

open Classical in
/-- **Condition (i).** The fraction of the leaves with at least `r` cells without the interior
condition is at most `2^{K-2} (2d 3^{-M})^r`. -/
theorem interior_failures_le [NeZero d] (n0 : ℤ) (z : Fin d → ℤ) {b Mdep K ι : ℕ}
    (hι : ι < Mdep + b + 2) (hK : 2 ≤ K) (r : ℕ) :
    (cellAvg (cellIndex d (-(n0 + K * (Mdep + b + 2 : ℕ))) (-n0)) fun y ↦
      if r ≤ ((Finset.Icc 1 (K - 2)).filter fun j ↦ ¬ IsInterior n0 z b (Mdep + b + 2) ι j
        (cellOf (innerScale n0 b (Mdep + b + 2) ι j)
          (latticePt (-n0) z + latticePt (-(n0 + K * (Mdep + b + 2 : ℕ))) y))).card then (1 : ℝ)
      else 0) ≤ 2 ^ (K - 2) * (2 * d * (3 : ℝ) ^ (-(Mdep : ℤ))) ^ r := by
  set Mb := Mdep + b + 2 with hMb
  let s (j : ℕ) : ℤ := if j = 0 then -n0 else innerScale n0 b Mb ι j
  let o (j : ℕ) : ℤ := outerScale n0 Mb ι (j + 1)
  have hs0 : s 0 = -n0 := rfl
  have hs1 (j : ℕ) : s (j + 1) = innerScale n0 b Mb ι (j + 1) := rfl
  have hso (j : ℕ) : s (j + 1) ≤ o j := by
    simp only [hs1, o, innerScale]
    lia
  have hos (j : ℕ) : o j ≤ s j - Mdep := by
    rcases j with _ | j
    · simp only [hs0, o, outerScale, hMb]
      push_cast
      lia
    · rw [hs1, innerScale_sub]
  have hm : -(n0 + K * (Mb : ℕ)) ≤ s (K - 2) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
    rw [Nat.add_sub_cancel]
    rcases k with _ | k
    · rw [hs0]
      have : (0 : ℤ) ≤ ((0 + 2 : ℕ) : ℤ) * (Mb : ℕ) := by positivity
      lia
    · have := neg_le_innerScale n0 (b := b) (Mb := Mb) (by lia) hι le_rfl (j := k + 1)
      rw [hs1]
      lia
  refine le_of_eq_of_le ?_ (cellAvg_outer_layers_le (n := K - 2) (D := Mdep) (fun j _ ↦ hso j)
    (fun j _ ↦ hos j) hm z r)
  rw [hs0]
  congr 1
  funext y
  have hx : cellOf (-n0) (latticePt (-n0) z + latticePt (-(n0 + K * (Mb : ℕ))) y) = z :=
    cellOf_eq_of_mem (TwoLevel.two_window_grid_centre_mem_iff.2 y.2)
  set x := latticePt (-n0) z + latticePt (-(n0 + K * (Mb : ℕ))) y
  have hiff (j : ℕ) : IsInterior n0 z b Mb ι (j + 1) (cellOf (innerScale n0 b Mb ι (j + 1)) x) ↔
      cube (latticePt (o j) (cellOf (o j) x)) (o j + 1) ⊆
        cube (latticePt (s j) (cellOf (s j) x)) (s j) := by
    have h1 := gnsplit_cellOf_cellOf (hso j) x
    rw [hs1] at h1
    rw [IsInterior, h1, enclosingCell]
    rcases j with _ | j
    · rw [ite_eq_left rfl, hs0, hx]
    · rw [ite_eq_right (by lia), Nat.add_sub_cancel,
        gnsplit_cellOf_cellOf (innerScale_anti n0 b Mb ι (Nat.le_succ (j + 1))), hs1]
  have himage : ((Finset.Icc 1 (K - 2)).filter fun j ↦
      ¬ IsInterior n0 z b Mb ι j (cellOf (innerScale n0 b Mb ι j) x)) =
      ((Finset.range (K - 2)).filter fun j ↦ ¬ cube (latticePt (o j) (cellOf (o j) x)) (o j + 1) ⊆
        cube (latticePt (s j) (cellOf (s j) x)) (s j)).image (· + 1) := ?_
  · rw [himage, Finset.card_image_of_injective _ (add_left_injective 1)]
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
    exact ⟨j, ⟨by lia, mt (hiff j).2 h⟩, rfl⟩
  · rintro ⟨j, ⟨h1, h⟩, rfl⟩
    exact ⟨⟨by lia, by lia⟩, mt (hiff j).1 h⟩

open Classical in
/-- **Condition (ii).** The scales `l'^ι_j` are distinct. If a property of the scales fails more than
`R` times for more than `M_b/8` shifts, it fails at `M_b R/8` scales at least. -/
theorem errors_card_le (n0 : ℤ) {b Mb K : ℕ} (hb : b + 2 ≤ Mb) {R : ℝ} (hR : 0 ≤ R)
    (P : ℤ → Prop) (h : (Mb : ℝ) < 8 * ((Finset.range Mb).filter fun ι ↦
      R < ((Finset.Icc 1 (K - 2)).filter fun j ↦ ¬ P (innerScale n0 b Mb ι j)).card).card) :
    Mb * R / 8 ≤ ((Finset.Icc (-(n0 + K * Mb) + 1 - 2) (-n0 - 2 - b)).filter fun l ↦ ¬ P l).card := by
  set S := (Finset.range Mb).filter fun ι ↦
    R < ((Finset.Icc 1 (K - 2)).filter fun j ↦ ¬ P (innerScale n0 b Mb ι j)).card
  let A (ι : ℕ) := (Finset.Icc 1 (K - 2)).filter fun j ↦ ¬ P (innerScale n0 b Mb ι j)
  have hcard : (S.sigma A).card ≤
      ((Finset.Icc (-(n0 + K * Mb) + 1 - 2) (-n0 - 2 - b)).filter fun l ↦ ¬ P l).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ innerScale n0 b Mb p.1 p.2) (fun p hp ↦ ?_)
      fun p hp p' hp' he ↦ ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hp
      have hι := Finset.mem_range.1 (Finset.mem_filter.1 h1).1
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h2
      obtain ⟨h5, h6⟩ := Finset.mem_Icc.1 h3
      have h7 := neg_le_innerScale n0 hb hι (show p.2 + 2 ≤ K by lia)
      have h8 := outerScale_le n0 Mb p.1 p.2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by lia, ?_⟩, h4⟩)
      simp only [innerScale]
      lia
    · have hι := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).1).1
      have hι' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp').1).1
      have he : p.1 + p.2 * Mb = p'.1 + p'.2 * Mb := by
        simp only [innerScale, outerScale] at he
        zify
        linarith only [he]
      have h1 : p.1 = p'.1 := by
        have := congrArg (· % Mb) he
        simpa only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hι, Nat.mod_eq_of_lt hι'] using this
      have h2 : p.2 = p'.2 := by
        rw [h1] at he
        exact Nat.eq_of_mul_eq_mul_right (by lia) (Nat.add_left_cancel he)
      exact Sigma.ext h1 (heq_of_eq h2)
  have h1 : S.card * R ≤ ((S.sigma A).card : ℝ) := by
    rw [Finset.card_sigma, Nat.cast_sum, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun ι hι ↦ (Finset.mem_filter.1 hι).2.le
  have h2 : ((S.sigma A).card : ℝ) ≤ _ := Nat.cast_le.2 hcard
  have h3 := mul_le_mul_of_nonneg_right h.le hR
  linarith only [h1, h2, h3]

open Classical in
/-- **Condition (iii).** For a fixed shift, at least `r` failures of (T2) have probability at most
`2^{K-2} exp(-(c/d³) r γ^{-3/4})`. -/
theorem exists_shell_failures (d : ℕ) [NeZero d] :
    ∃ c : ℝ, 0 < c ∧ ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      ∀ (n0 : ℤ) (b Mb ι K : ℕ), 0 ≤ n0 → 0 < Mb → ∀ (x : Vec d) (r : ℕ),
      M.P.toMeasure {ω | r ≤ ((Finset.Icc 1 (K - 2)).filter fun j ↦
        ¬ HasSmallUpperShells γ (innerScale n0 b Mb ι j)
          (cellOf (innerScale n0 b Mb ι j) x) ω).card} ≤
        2 ^ (K - 2) * ENNReal.ofReal (Real.exp (-(c / d ^ 3 * (r * γ ^ (-(3 / 4) : ℝ))))) := by
  obtain ⟨c, hc, H⟩ := exists_upperShell_gaussian d
  refine ⟨c, hc, fun γ cstar M hM n0 b Mb ι K hn0 hMb x r ↦ ?_⟩
  have hγ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hinj : Function.Injective (innerScale n0 b Mb ι) := fun j j' h ↦ by
    simp only [innerScale, outerScale] at h
    have h' : (j : ℤ) * Mb = j' * Mb := by linarith only [h]
    exact Int.ofNat_inj.1 (mul_right_cancel₀ (Int.natCast_ne_zero.2 hMb.ne') h')
  have h := (H γ cstar M hM ((Finset.Icc 1 (K - 2)).image (innerScale n0 b Mb ι)) (fun l hl ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hl
    have := outerScale_le n0 Mb ι j
    simp only [innerScale]
    lia) (fun l ↦ cellOf l x) x fun l _ ↦ Cells.mem_closure_cube_cellOf l x).2 r
      (γ ^ (-(3 / 8) : ℝ)) (Real.rpow_nonneg hγ.le _)
  rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.add_sub_cancel, ← Real.rpow_natCast
    (γ ^ (-(3 / 8) : ℝ)) 2, ← Real.rpow_mul hγ.le] at h
  norm_num only [Nat.cast_ofNat] at h
  refine (measure_mono fun ω hω ↦ ?_).trans (h.trans_eq (by norm_num))
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
  simpa only [HasSmallUpperShells, not_le] using hω

open Classical in
/-- **Condition (iv).** For a fixed shift, at least `r` failures of the bottom condition have
probability at most `2^{K-2} p^r`, under the hypotheses of `exists_bottomCount_tail`. -/
theorem exists_bottom_failures (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar p : ℝ} (hcstar : 0 < cstar)
    (hp : 0 < p) : ∃ (γ₀ Creg C₄ : ℝ) (J : ℕ), 0 < γ₀ ∧ ∀ γ (M : ABKModel d),
      IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ → ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ (Λ : ℝ)
      (Mdep : ℕ), J + 10 ≤ Mdep →
      Creg * Real.exp (2 * Creg) * Real.exp (-(2 * ((Mdep : ℝ) - J - 4))) ≤ p / 4 →
      (2 * d * C₄ * 3 ^ (2 * d)) ^ q * (3 : ℝ) ^ (-(7 / 4 * q * Mdep)) ≤
        2 * d * Real.exp (-decayExponent d Λ q) →
      ∀ (n0 : ℤ) (b ι K : ℕ), 2 ≤ K →
      (∀ j ∈ Finset.Icc 1 (K - 2), ∀ l, l = innerScale n0 b (Mdep + b + 2) ι j → ∀ v,
        M.P.toMeasure {ω | 2 * d * Real.exp (-decayExponent d Λ q) <
          cellAvg (cellIndex d (l - Mdep) l) fun y ↦ Matrix.trace (windowEnergyTensor M
            (latticePt l v) (l + 2) (cube (latticePt l v + latticePt (l - Mdep) y) (l - Mdep)) ω) ^ q}
          ≤ ENNReal.ofReal (p / 4)) →
      ∀ (x : Vec d) (r : ℕ), M.P.toMeasure {ω | r ≤ ((Finset.Icc 1 (K - 2)).filter fun j ↦
        ¬ HasSmallBottom M q Λ Mdep (innerScale n0 b (Mdep + b + 2) ι j)
          (cellOf (innerScale n0 b (Mdep + b + 2) ι j) x) ω).card} ≤
        2 ^ (K - 2) * ENNReal.ofReal p ^ r := by
  obtain ⟨γ₀, Creg, C₄, J, hγ₀, H⟩ := exists_bottomCount_tail d hd hcstar hp
  refine ⟨γ₀, Creg, C₄, J, hγ₀, ?_⟩
  intro γ M hM hR hγ q hq Λ Mdep hJ hdepth harith n0 b ι K hK hblock x r
  set Mb := Mdep + b + 2 with hMb
  let L := innerScale n0 b Mb ι (K - 1)
  let j (t : Fin (K - 2)) : ℕ := K - 2 - t
  have hj (t : Fin (K - 2)) : j t ∈ Finset.Icc 1 (K - 2) := Finset.mem_Icc.2 ⟨by lia, by lia⟩
  have hl (t : Fin (K - 2)) : innerScale n0 b Mb ι (j t) = L + (t + 1 : ℕ) * Mb := by
    rw [innerScale_eq n0 b Mb ι (k := t + 1), show j t + (t + 1) = K - 1 by lia]
  have hL (t : Fin (K - 2)) : L ≤ innerScale n0 b Mb ι (j t) :=
    innerScale_anti n0 b Mb ι (by lia)
  refine (measure_mono fun ω hω ↦ ?_).trans (H γ M hM hR hγ q hq Λ Mdep Mb (by lia) hJ hdepth harith
    L (cellOf L x) (K - 2) (fun t ↦ innerScale n0 b Mb ι (j t)) hl
    (fun t v ↦ hblock (j t) (hj t) _ rfl v) r)
  refine le_trans hω (Finset.card_le_card_of_surjOn j fun i hi ↦ ?_)
  obtain ⟨hi, hbot⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  have hji : j ⟨K - 2 - i, by lia⟩ = i := Nat.sub_sub_self h2
  refine ⟨⟨K - 2 - i, by lia⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), hji⟩
  rw [gnsplit_cellOf_cellOf (hL _), hji]
  exact hbot

end ScalarMultifractal.ExceptionalLeaves
