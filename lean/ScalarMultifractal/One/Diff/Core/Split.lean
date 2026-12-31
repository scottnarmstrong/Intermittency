module

public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import ScalarMultifractal.One.Diff.Core.Variables
import AnomalousScaling.Prelim.Count.WhitneyError
import IntermittentField.Genealogy.Split.Start.Geom

/-! # The test (T1) at two centres: Claim B, (B1)

Source: `sections/14b-one.tex:379-393`. AZ bounds the errors of a path of cubes by the variables `Ξ` and
`Ψ` of the path. It is applied to the path of the centre `x` of the small cell `I`, with marks added at
all the scales between that of `I` and that of the buffer cell. The added marks do not change the cubes
of the path at the larger scales, and they put the Whitney cubes of the scale `l'` on the lattice
`3^{l'-1} ℤ^d`. So the cubes far from the buffer cell belong to the family of its centre `z`, and the others
to a family of the point `x`. This replaces the two stopping rules of the source. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open ScalarMultifractal.One.Diff.Moments
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

/-- With the largest mark `t` below `l`, the centre of the path is the centre of the cell of scale
`t + 1`. -/
theorem pathCentre_eq {T : Finset ℤ} {l t : ℤ} (ht : t ∈ T) (htl : t + 2 ≤ l)
    (hmax : ∀ s ∈ T, s + 2 ≤ l → s ≤ t) (x : Vec d) :
    pathCentre T l x = latticePt (t + 1) (cellOf (t + 1) x) := by
  have hm : t ∈ T.filter fun t ↦ t + 2 ≤ l := Finset.mem_filter.2 ⟨ht, htl⟩
  have hne : (T.filter fun t ↦ t + 2 ≤ l).Nonempty := ⟨_, hm⟩
  have h : (T.filter fun t ↦ t + 2 ≤ l).max' hne = t :=
    le_antisymm (Finset.max'_le _ _ _ fun s hs ↦
      hmax s (Finset.mem_filter.1 hs).1 (Finset.mem_filter.1 hs).2) (Finset.le_max' _ _ hm)
  rw [pathCentre, dite_eq_left hne]
  ext i
  simp only [h, latticePt, cellOf, Pi.smul_apply, smul_eq_mul, round_eq]

private theorem pathCentre_eq_self {T : Finset ℤ} {l : ℤ} (h : ∀ t ∈ T, l < t + 2) (x : Vec d) :
    pathCentre T l x = x := by
  rw [pathCentre, dite_eq_right]
  rintro ⟨t, ht⟩
  have := h t (Finset.mem_filter.1 ht).1
  have := (Finset.mem_filter.1 ht).2
  lia

/-- A point of the lattice of the scale `i` is in the lattices of the smaller scales. -/
private theorem exists_smul_eq {i l : ℤ} (h : l ≤ i) (p n : Fin d → ℤ) :
    ∃ m : Fin d → ℤ, latticePt i p + (3 : ℝ) ^ l • (fun a ↦ (n a : ℝ)) =
      (3 : ℝ) ^ l • fun a ↦ (m a : ℝ) := by
  refine ⟨fun a ↦ 3 ^ (i - l).toNat * p a + n a, ?_⟩
  ext a
  have h3 : (3 : ℝ) ^ i = (3 : ℝ) ^ l * 3 ^ (i - l).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by lia), ← zpow_add₀ three_ne_zero, add_sub_cancel]
  simp only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h3]
  push_cast; ring

/-- The marks added below the buffer cell. -/
private theorem pathCentre_added {T : Finset ℤ} {n i : ℤ} (hT : ∀ t ∈ T, n ≤ t) (hi : i ≤ n)
    (x : Vec d) :
    (∀ l ≤ i, pathCentre (T ∪ Finset.Icc (i - 1) (n - 1)) l x = x) ∧
    (∀ l, i < l → l ≤ n + 1 → pathCentre (T ∪ Finset.Icc (i - 1) (n - 1)) l x =
      latticePt (l - 1) (cellOf (l - 1) x)) ∧
    ∀ l, n + 1 ≤ l → pathCentre (T ∪ Finset.Icc (i - 1) (n - 1)) l x =
      pathCentre T l (latticePt n (cellOf n x)) := by
  refine ⟨fun l hl ↦ pathCentre_eq_self (fun t ht ↦ ?_) x, fun l hl hln ↦ ?_, fun l hl ↦ ?_⟩
  · rcases Finset.mem_union.1 ht with h | h
    · have := hT t h; lia
    · have := Finset.mem_Icc.1 h; lia
  · have h := pathCentre_eq (T := T ∪ Finset.Icc (i - 1) (n - 1)) (l := l) (t := l - 2)
      (Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨by lia, by lia⟩)) (by lia) (fun s _ hs ↦ by lia) x
    rwa [show l - 2 + 1 = l - 1 by ring] at h
  · by_cases hne : (T.filter fun t ↦ t + 2 ≤ l).Nonempty
    · obtain ⟨ht, htl⟩ := Finset.mem_filter.1 ((T.filter fun t ↦ t + 2 ≤ l).max'_mem hne)
      have hmax (s : ℤ) (hs : s ∈ T) (hsl : s + 2 ≤ l) := Finset.le_max' _ _
        (Finset.mem_filter.2 ⟨hs, hsl⟩ : s ∈ T.filter fun t ↦ t + 2 ≤ l)
      have hnt := hT _ ht
      rw [pathCentre_eq ht htl hmax, pathCentre_eq (Finset.mem_union_left _ ht) htl fun s hs hsl ↦ ?_,
        gnsplit_cellOf_cellOf (by lia)]
      rcases Finset.mem_union.1 hs with h | h
      · exact hmax s h hsl
      · have := Finset.mem_Icc.1 h; lia
    · have hno (t : ℤ) (ht : t ∈ T) : l < t + 2 := by
        by_contra! h
        exact hne ⟨t, Finset.mem_filter.2 ⟨ht, h⟩⟩
      rw [pathCentre_eq_self hno, pathCentre_eq (t := n - 1)
        (Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨by lia, by lia⟩)) (by lia) fun s hs hsl ↦ ?_,
        sub_add_cancel]
      rcases Finset.mem_union.1 hs with h | h
      · have := hno s h; lia
      · exact (Finset.mem_Icc.1 h).2

/-- The point `x` is in the cell of scale `n` centred at `latticePt n (cellOf n x)`. -/
private theorem norm_sub_centre_le (n : ℤ) (x : Vec d) :
    ‖x - latticePt n (cellOf n x)‖ ≤ (3 : ℝ) ^ n / 2 := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_
  have h := abs_sub_round (x a / (3 : ℝ) ^ n)
  have h1 : (x - latticePt n (cellOf n x)) a =
      (3 : ℝ) ^ n * (x a / (3 : ℝ) ^ n - round (x a / (3 : ℝ) ^ n)) := by
    simp only [Pi.sub_apply, latticePt, cellOf, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [Real.norm_eq_abs, h1, abs_mul, abs_of_pos h3]
  linarith [mul_le_mul_of_nonneg_left h h3.le]

/-- The Whitney cubes of the path of `x` belong to the wide family of the centre `z` of the buffer
cell at the sites `ι ≥ n + 2`, and to the wide family of `x` at the other sites. -/
private theorem whitneyCentres_subset [NeZero d] {T : Finset ℤ} {n i : ℤ} (hT : ∀ t ∈ T, n ≤ t)
    (hi : i ≤ n) (p : Fin d → ℤ) (ι l' : ℤ) :
    (n + 2 ≤ ι → whitneyCentres (2 * (3 : ℝ) ^ separationDepth d)
      (T ∪ Finset.Icc (i - 1) (n - 1)) (latticePt i p) ι l' ⊆
        wideCentres T (latticePt n (cellOf n (latticePt i p))) ι l') ∧
    (ι < n + 2 → whitneyCentres (2 * (3 : ℝ) ^ separationDepth d)
      (T ∪ Finset.Icc (i - 1) (n - 1)) (latticePt i p) ι l' ⊆ wideCentres ∅ (latticePt i p) ι l') := by
  have hN : (100 : ℝ) ≤ (3 : ℝ) ^ separationDepth d := by
    have h1 : (1 : ℝ) ≤ Real.sqrt d :=
      Real.one_le_sqrt.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
    linarith [le_three_pow_separationDepth d]
  set x := latticePt i p with hx
  set z := latticePt n (cellOf n x) with hz
  obtain ⟨h1, h2, h3⟩ := pathCentre_added hT hi x
  have hself {y : Vec d} : y ∈ cube y l' :=
    mem_cube_iff_norm_sub_lt.2 (by rw [sub_self, norm_zero]; positivity)
  -- below the buffer cell all the centres are in `3^{l'-1} ℤ^d`
  have hlow {y : Vec d} (hl : l' ≤ n + 1) (hy : y ∈ pathLattice (T ∪ Finset.Icc (i - 1) (n - 1)) x l') :
      ∃ m : Fin d → ℤ, y = (3 : ℝ) ^ (l' - 1) • fun a ↦ (m a : ℝ) := by
    have hthree (m : Fin d → ℤ) : (3 : ℝ) ^ l' • (fun a ↦ (m a : ℝ)) =
        (3 : ℝ) ^ (l' - 1) • fun a ↦ ((3 * m a : ℤ) : ℝ) := by
      ext a
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show l' = l' - 1 + 1 by ring, zpow_add_one₀ three_ne_zero, add_sub_cancel_right]
      push_cast; ring
    obtain ⟨m, rfl | rfl⟩ := hy
    · rw [hthree]
      rcases le_or_gt l' i with hli | hli
      · rw [h1 l' hli]
        exact exists_smul_eq (by lia) p _
      · rw [h2 l' hli hl]
        exact exists_smul_eq le_rfl _ _
    · exact ⟨_, hthree m⟩
  refine ⟨fun hι y hy ↦ ?_, fun hι y hy ↦ ?_⟩
  · have hxz : ‖x - z‖ ≤ (3 : ℝ) ^ (ι - 2) / 2 := (norm_sub_centre_le n x).trans
      (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by lia)) two_pos.le)
    have hpos : (0 : ℝ) < (3 : ℝ) ^ (ι - 2) := by positivity
    have e1 : (3 : ℝ) ^ (ι - 1) = 3 * (3 : ℝ) ^ (ι - 2) := by
      rw [show ι - 1 = ι - 2 + 1 by ring, zpow_add_one₀ three_ne_zero, mul_comm]
    have e2 : (3 : ℝ) ^ ι = 9 * (3 : ℝ) ^ (ι - 2) := by
      rw [show ι = ι - 2 + 2 by ring, zpow_add₀ three_ne_zero, add_sub_cancel_right]; norm_num; ring
    have e3 : (3 : ℝ) ^ (ι + 1) = 27 * (3 : ℝ) ^ (ι - 2) := by
      rw [zpow_add_one₀ three_ne_zero, e2]; ring
    obtain ⟨hlat, hlow1, hup, hfar⟩ := hy
    have hsm := hfar y hself
    refine ⟨?_, ?_, ?_, fun q hq ↦ ?_⟩
    · rcases le_or_gt l' (n + 1) with hl | hl
      · exact Or.inr (hlow hl hlat)
      · left
        obtain ⟨m, hm⟩ := hlat
        exact ⟨m, by rwa [h3 l' (by lia)] at hm⟩
    · have := norm_sub_le_norm_sub_add_norm_sub y z x
      rw [norm_sub_rev z x] at this
      linarith
    · have := norm_sub_le_norm_sub_add_norm_sub y x z
      linarith
    · have h4 := hfar q hq
      have h5 := mem_cube_iff_norm_sub_lt.1 hq
      have h6 := norm_sub_le_norm_sub_add_norm_sub y q x
      rw [norm_sub_rev y q] at h6
      have h7 := norm_sub_le_norm_sub_add_norm_sub q z x
      rw [norm_sub_rev z x] at h7
      have h8 : (0 : ℝ) < (3 : ℝ) ^ l' := by positivity
      nlinarith
  · have h5 := add_five_le_of_mem_whitneyCentres (Cd := 2 * (3 : ℝ) ^ separationDepth d)
      (by linarith) hy
    obtain ⟨hlat, hlow1, hup, hfar⟩ := hy
    refine ⟨Or.inr (hlow (by lia) hlat), ?_, ?_, fun q hq ↦ ?_⟩
    · exact (zpow_le_zpow_right₀ (by norm_num) (by lia)).trans hlow1
    · exact hup.trans_le (zpow_le_zpow_right₀ (by norm_num) (by lia))
    · have h8 : (0 : ℝ) < (3 : ℝ) ^ separationDepth d * (3 : ℝ) ^ l' := by positivity
      linarith [hfar q hq]

/-- **Claim B, (B1), at two centres.** Let `x` be a lattice point of the scale `i ≤ n`, let `z` be the centre of its
cell of scale `n`, and let the marks `T` be at least `n`. If the path of `z` has an error larger than `ε`
at a scale `k ≥ n + 2`, then one of the five parts of `Ξ_k` and `Ψ_k` is larger than `t_*/4`. -/
theorem exists_two_centre (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar ε : ℝ} (hcstar : 0 < cstar)
    (hε : 0 < ε) :
    ∃ tst γ₀ : ℝ, tst ∈ Set.Ioc 0 1 ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar →
      γ ≤ γ₀ → ∀ᵐ ω ∂M.P.toMeasure, ∀ (T : Finset ℤ) (n i ℓ : ℤ) (p : Fin d → ℤ), i ≤ n →
        (∀ t ∈ T, n ≤ t) → ∀ k : ℤ, n + 2 ≤ k →
        (∃ m ≥ k, ε < pathError M.nu (sigmaBar M) T 1 ω (latticePt n (cellOf n (latticePt i p))) k m) →
        ENNReal.ofReal (tst / 4) <
            xiPart M T (latticePt n (cellOf n (latticePt i p))) (Set.Ici (n + 2)) k ω ∨
          ENNReal.ofReal (tst / 4) <
            psiPart γ T (latticePt n (cellOf n (latticePt i p))) (Set.Icc (n + 2) ℓ) k ω ∨
          ENNReal.ofReal (tst / 4) < xiPart M ∅ (latticePt i p) (Set.Iio (n + 2)) k ω ∨
          ENNReal.ofReal (tst / 4) <
            psiPart γ T (latticePt n (cellOf n (latticePt i p))) (Set.Iio (n + 2)) k ω ∨
          ENNReal.ofReal (tst / 4) <
            psiPart γ T (latticePt n (cellOf n (latticePt i p))) (Set.Ioi ℓ) k ω := by
  have hN : (100 : ℝ) ≤ 2 * (3 : ℝ) ^ separationDepth d := by
    have h1 : (1 : ℝ) ≤ Real.sqrt d :=
      Real.one_le_sqrt.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
    linarith [le_three_pow_separationDepth d]
  obtain ⟨t₀, γ₀, ht₀, hγ₀, H⟩ := pre_count_bad_scale_event d hd cstar hcstar ε hε _ hN
  refine ⟨t₀, γ₀, ht₀, hγ₀, fun γ M hM hγ ↦ ?_⟩
  filter_upwards [H γ M hM hγ] with ω hω T n i ℓ p hi hT k hk herr
  set x := latticePt i p with hx
  set z := latticePt n (cellOf n x) with hz
  set T' := T ∪ Finset.Icc (i - 1) (n - 1) with hT'
  have hc : pathCentre T' k x = pathCentre T k z := (pathCentre_added hT hi x).2.2 k (by lia)
  have hψ : countPsi γ T' ω x k = countPsi γ T ω z k := by
    simp only [countPsi, countPsiS, countZeta, hc]
  have hξ : countXi (2 * (3 : ℝ) ^ separationDepth d) M.nu (sigmaBar M) T' ω x k ≤
      xiPart M T z (Set.Ici (n + 2)) k ω + xiPart M ∅ x (Set.Iio (n + 2)) k ω := by
    rw [xiPart, xiPart, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun a ↦ ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    obtain ⟨h1, h2⟩ := And.intro
      (fun l' ↦ (whitneyCentres_subset hT hi p (k - a) l').1)
      (fun l' ↦ (whitneyCentres_subset hT hi p (k - a) l').2)
    rcases le_or_gt (n + 2) (k - (a : ℤ)) with h | h
    · rw [Set.indicator_of_mem (Set.mem_Ici.2 h)]
      refine le_add_right (ENNReal.tsum_le_tsum fun b ↦ mul_le_mul_right ?_ _)
      exact biSup_mono fun y hy ↦ h1 _ h hy
    · rw [Set.indicator_of_mem (s := Set.Iio (n + 2)) (Set.mem_Iio.2 h)]
      refine le_add_left (ENNReal.tsum_le_tsum fun b ↦ mul_le_mul_right ?_ _)
      exact biSup_mono fun y hy ↦ h2 _ h hy
  have herr' : ∃ m ≥ k, ε < pathError M.nu (sigmaBar M) T' 1 ω x k m := by
    simpa only [pathError, hc] using herr
  have h4 : (0 : ℝ) ≤ t₀ / 4 := by linarith [ht₀.1]
  by_contra! hn
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  rcases hω T' x k herr' with h | h
  · refine (h.trans_le (hξ.trans (add_le_add n1 n3))).not_ge ?_
    rw [← ENNReal.ofReal_add h4 h4]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [hψ] at h
    refine (h.trans_le ((countPsi_le_add γ T z k ω (S₁ := Set.Icc (n + 2) ℓ) (S₂ := Set.Iio (n + 2))
      (S₃ := Set.Ioi ℓ) fun m ↦ ?_).trans (add_le_add (add_le_add n2 n4) n5))).not_ge ?_
    · simp only [Set.mem_Icc, Set.mem_Iio, Set.mem_Ioi]; lia
    · rw [← ENNReal.ofReal_add h4 h4, ← ENNReal.ofReal_add (by linarith) h4]
      exact ENNReal.ofReal_le_ofReal (by linarith)

end ScalarMultifractal.One.Diff.Core
