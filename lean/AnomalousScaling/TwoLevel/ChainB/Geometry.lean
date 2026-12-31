module

public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.Defs.Box
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import AnomalousScaling.Prelim.Shared.Subdivision
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The geometry of the partition cells

AZ `sections/09-two-levels.tex:169-171`: the cubes of scale `l` are products of intervals; each
point lies in boundedly many of the sets `S_{k,y}`, and only finitely many of them meet a bounded
set; and the volume facts on `Q_{k,y} ∩ Ξ`, on `Ξ_l(x) = (x + □_l) ∩ Ξ` and on boxes.
-/

public section

open MeasureTheory Homogenization
open scoped Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

theorem chain_mem_cube {x w : Vec d} {l : ℤ} :
    w ∈ cube x l ↔ ∀ a, |w a - x a| < (3 : ℝ) ^ l / 2 :=
  Root.rootNear_mem_cube_iff

theorem chain_mem_support {k : ℤ} {y : Fin d → ℤ} {w : Vec d} :
    w ∈ partitionSupport k y ↔ ∀ a, |w a - (3 : ℝ) ^ k * y a| ≤ 3 / 4 * (3 : ℝ) ^ k := by
  rw [partitionSupport, Set.mem_univ_pi]
  refine forall_congr' fun a ↦ ?_
  simp only [latticePt, Pi.smul_apply, smul_eq_mul, Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]

theorem chain_mem_cell {k : ℤ} {y : Fin d → ℤ} {w : Vec d} :
    w ∈ cube (latticePt k y) (k + 1) ↔
      ∀ a, |w a - (3 : ℝ) ^ k * y a| < 3 / 2 * (3 : ℝ) ^ k := by
  rw [chain_mem_cube, zpow_add_one₀ (three_ne_zero' ℝ),
    show (3 : ℝ) ^ k * 3 / 2 = 3 / 2 * (3 : ℝ) ^ k by ring]
  rfl

theorem chain_measurableSet_cube_pair (l : ℤ) :
    MeasurableSet {p : Vec d × Vec d | p.2 ∈ cube p.1 l} := by
  have e : {p : Vec d × Vec d | p.2 ∈ cube p.1 l} =
      ⋂ a, {p : Vec d × Vec d | |p.2 a - p.1 a| < (3 : ℝ) ^ l / 2} := by
    ext p
    simp [chain_mem_cube]
  rw [e]
  exact MeasurableSet.iInter fun a ↦ measurableSet_lt
    (continuous_abs.measurable.comp (((measurable_pi_apply a).comp measurable_snd).sub
      ((measurable_pi_apply a).comp measurable_fst))) measurable_const

/-! ### Counting the cells -/

/-- Integer points whose coordinates lie in intervals of length `L < n`. -/
theorem chain_card_le {Y : Finset (Fin d → ℤ)} (α : Fin d → ℝ) {L : ℝ} {n : ℕ} (hL : L < n)
    (h : ∀ y ∈ Y, ∀ a, α a ≤ y a ∧ (y a : ℝ) ≤ α a + L) : Y.card ≤ n ^ d := by
  have hsub : Y ⊆ Fintype.piFinset fun a ↦ Finset.Ico ⌈α a⌉ (⌈α a⌉ + n) := fun y hy ↦ by
    rw [Fintype.mem_piFinset]
    intro a
    rw [Finset.mem_Ico]
    refine ⟨Int.ceil_le.2 (h y hy a).1, ?_⟩
    have h1 : (y a : ℝ) < (⌈α a⌉ : ℝ) + n := by
      linarith only [(h y hy a).2, Int.le_ceil (α a), hL]
    exact_mod_cast h1
  refine (Finset.card_le_card hsub).trans_eq ?_
  simp

/-- The cells `S_{k,y}` that meet a set of side lengths at most `c 3^k`. -/
theorem chain_card_meet {Y : Finset (Fin d → ℤ)} {k : ℤ} {A : Set (Vec d)} (α : Vec d) {c : ℝ}
    {n : ℕ} (hc : c + 3 / 2 < n)
    (hA : ∀ w ∈ A, ∀ a, α a ≤ w a ∧ w a ≤ α a + c * (3 : ℝ) ^ k)
    (hY : ∀ y ∈ Y, (partitionSupport k y ∩ A).Nonempty) : Y.card ≤ n ^ d := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  refine chain_card_le (fun a ↦ α a / (3 : ℝ) ^ k - 3 / 4) hc fun y hy a ↦ ?_
  obtain ⟨w, hw, hwA⟩ := hY y hy
  have h1 := abs_le.1 (chain_mem_support.1 hw a)
  have h2 := hA w hwA a
  have e : α a / (3 : ℝ) ^ k * (3 : ℝ) ^ k = α a := div_mul_cancel₀ _ h3.ne'
  constructor
  · refine le_of_mul_le_mul_right ?_ h3
    rw [sub_mul, e]
    linarith only [h1.1, h1.2, h2.1, h2.2]
  · refine le_of_mul_le_mul_right ?_ h3
    rw [add_mul, sub_mul, e]
    linarith only [h1.1, h1.2, h2.1, h2.2]

/-- Only finitely many `S_{k,y}` meet a bounded set. -/
theorem chain_exists_index (k : ℤ) {A : Set (Vec d)} (hA : Bornology.IsBounded A) :
    ∃ Y : Finset (Fin d → ℤ), ∀ y, y ∈ Y ↔ (partitionSupport k y ∩ A).Nonempty := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  obtain ⟨R, hR⟩ := hA.exists_norm_le
  set N : ℤ := ⌈R / (3 : ℝ) ^ k + 1⌉ with hN
  have hfin : {y : Fin d → ℤ | (partitionSupport k y ∩ A).Nonempty}.Finite := by
    refine (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-N) N).finite_toSet.subset fun y hy ↦ ?_
    obtain ⟨w, hw, hwA⟩ := hy
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro a
    have h1 := abs_le.1 (chain_mem_support.1 hw a)
    have h2 := abs_le.1 ((norm_le_pi_norm w a).trans (hR w hwA))
    have h4 : |(y a : ℝ)| ≤ R / (3 : ℝ) ^ k + 1 := by
      refine le_of_mul_le_mul_right ?_ h3
      rw [add_mul, div_mul_cancel₀ _ h3.ne', ← abs_of_pos h3, ← abs_mul, abs_of_pos h3, abs_le]
      constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3]
    have h5 : |y a| ≤ N := by exact_mod_cast h4.trans (Int.le_ceil _)
    exact Finset.mem_Icc.2 (abs_le.1 h5)
  exact ⟨hfin.toFinset, fun y ↦ hfin.mem_toFinset⟩

/-- On `A` the sum over all `y` reduces to the cells meeting `A`. -/
theorem chain_tsum_eq_sum (j : Algsuperdiff.Frozen.Assumptions.ShellField d) {k : ℤ}
    {A : Set (Vec d)} {Y : Finset (Fin d → ℤ)}
    (hY : ∀ y, (partitionSupport k y ∩ A).Nonempty → y ∈ Y) {x : Vec d} (hx : x ∈ A)
    (F : (Fin d → ℤ) → ℝ) :
    ∑' y, F y • partitionShell j k y x = ∑ y ∈ Y, F y • partitionShell j k y x := by
  refine tsum_eq_sum fun y hy ↦ ?_
  rw [partitionShell_eq_zero j fun h ↦ hy (hY y ⟨x, h, hx⟩), smul_zero]

/-! ### Volumes -/

theorem chain_volume_cube_ne_top (x : Vec d) (l : ℤ) : volume (cube x l) ≠ ⊤ :=
  (isBox_cube x l).isBounded.measure_lt_top.ne

/-- A box around a point of a box. -/
theorem chain_volume_ge {a b p : Vec d} (hp : p ∈ Set.univ.pi fun i ↦ Set.Ioo (a i) (b i))
    {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hcr : c ≤ r) (hcb : ∀ i, c ≤ b i - a i)
    {A : Set (Vec d)} (hA : volume A ≠ ⊤)
    (hsub : ∀ w ∈ Set.univ.pi (fun i ↦ Set.Ioo (a i) (b i)), (∀ i, |w i - p i| < r) → w ∈ A) :
    c ^ d ≤ (volume A).toReal := by
  set a' : Vec d := fun i ↦ max (a i) (p i - r)
  set b' : Vec d := fun i ↦ min (b i) (p i + r)
  have hp' : ∀ i, a i < p i ∧ p i < b i := fun i ↦ hp i (Set.mem_univ i)
  have hlen : ∀ i, c ≤ b' i - a' i := fun i ↦ by
    have h1 := hp' i
    have h2 := hcb i
    rw [le_sub_iff_add_le]
    refine le_min ?_ ?_ <;> rw [← le_sub_iff_add_le'] <;> refine max_le ?_ ?_ <;>
      linarith only [h1.1, h1.2, h2, hcr, hr]
  have hab : ∀ i, a' i ≤ b' i := fun i ↦ by linarith only [hlen i, hc]
  have hsub' : (Set.univ.pi fun i ↦ Set.Ioo (a' i) (b' i)) ⊆ A := fun w hw ↦ by
    refine hsub w (fun i _ ↦ ?_) fun i ↦ ?_
    · have h := hw i (Set.mem_univ i)
      exact ⟨(le_max_left _ _).trans_lt h.1, h.2.trans_le (min_le_left _ _)⟩
    · have h := hw i (Set.mem_univ i)
      have h1 := (le_max_right _ _).trans_lt h.1
      have h2 := h.2.trans_le (min_le_right _ _)
      rw [abs_lt]
      constructor <;> linarith only [h1, h2]
  refine le_trans ?_ (ENNReal.toReal_mono hA (measure_mono hsub'))
  rw [Real.volume_pi_Ioo_toReal hab]
  refine le_trans (le_of_eq ?_) (Finset.prod_le_prod₀ (fun _ _ ↦ hc) fun i _ ↦ hlen i)
  simp

/-- A cell `S_{k,y}` meeting a box of side lengths at least `3^k / 4` gives `Q_{k,y}` a fixed
fraction of a cube of scale `k` in the box (`09:171`). -/
theorem chain_volume_cell_inter_box {k i : ℤ} {y : Fin d → ℤ} {B : Set (Vec d)} (hB : IsBox B i)
    (hki : k ≤ i) (hmeet : (partitionSupport k y ∩ B).Nonempty) :
    ((3 : ℝ) ^ k / 4) ^ d ≤ (volume (cube (latticePt k y) (k + 1) ∩ B)).toReal := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have hfin : volume (cube (latticePt k y) (k + 1) ∩ B) ≠ ⊤ :=
    ne_top_of_le_ne_top (chain_volume_cube_ne_top _ _) (measure_mono Set.inter_subset_left)
  obtain ⟨a, b, rfl, hab⟩ := hB
  obtain ⟨p, hpS, hpB⟩ := hmeet
  refine chain_volume_ge hpB (r := 3 / 4 * (3 : ℝ) ^ k) (by positivity) (by positivity)
    (by linarith only [h3]) (fun a' ↦ ?_) hfin fun w hw hwp ↦ ⟨chain_mem_cell.2 fun a' ↦ ?_, hw⟩
  · have h : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ i := zpow_le_zpow_right₀ (by norm_num) hki
    linarith only [h, (hab a').1]
  · have h1 := abs_lt.1 (hwp a')
    have h2 := abs_le.1 (chain_mem_support.1 hpS a')
    rw [abs_lt]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

/-- `Q_{k,y} ∩ Ξ ⊆ Ξ_{k+2}(x)` with `|Ξ_{k+2}(x)| ≤ 12^d |Q_{k,y} ∩ Ξ|` (`09:171`). -/
theorem chain_cell_subset {z x : Vec d} {mΞ k : ℤ} {y : Fin d → ℤ}
    (hmeet : (partitionSupport k y ∩ cube z mΞ).Nonempty)
    (hxy : ∀ a, |x a - (3 : ℝ) ^ k * y a| ≤ (3 : ℝ) ^ (k + 1)) :
    cube (latticePt k y) (k + 1) ∩ cube z mΞ ⊆ cube x (k + 2) ∩ cube z mΞ ∧
      0 < (volume (cube (latticePt k y) (k + 1) ∩ cube z mΞ)).toReal ∧
      (volume (cube x (k + 2) ∩ cube z mΞ)).toReal ≤
        12 ^ d * (volume (cube (latticePt k y) (k + 1) ∩ cube z mΞ)).toReal := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have hm : (0 : ℝ) < (3 : ℝ) ^ mΞ := zpow_pos three_pos _
  have e1 : (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by
    rw [zpow_add₀ (three_ne_zero' ℝ), zpow_one, mul_comm]
  have e2 : (3 : ℝ) ^ (k + 2) = 9 * (3 : ℝ) ^ k := by
    rw [zpow_add₀ (three_ne_zero' ℝ), mul_comm]
    norm_num
  have hsub : cube (latticePt k y) (k + 1) ∩ cube z mΞ ⊆ cube x (k + 2) ∩ cube z mΞ := by
    rintro w ⟨hw, hwΞ⟩
    refine ⟨chain_mem_cube.2 fun a ↦ ?_, hwΞ⟩
    have h1 := abs_lt.1 (chain_mem_cell.1 hw a)
    have h2 := abs_le.1 (hxy a)
    rw [e1] at h2
    rw [e2, abs_lt]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3]
  have hfin : volume (cube (latticePt k y) (k + 1) ∩ cube z mΞ) ≠ ⊤ :=
    ne_top_of_le_ne_top (chain_volume_cube_ne_top _ _) (measure_mono Set.inter_subset_left)
  set c : ℝ := min (3 / 4 * (3 : ℝ) ^ k) ((3 : ℝ) ^ mΞ) with hc
  have hc0 : 0 < c := lt_min (by positivity) hm
  have hlow : c ^ d ≤ (volume (cube (latticePt k y) (k + 1) ∩ cube z mΞ)).toReal := by
    obtain ⟨p, hpS, hpΞ⟩ := hmeet
    rw [chain_cube_eq_pi z mΞ] at hpΞ hfin ⊢
    refine chain_volume_ge hpΞ (r := 3 / 4 * (3 : ℝ) ^ k) (by positivity) hc0.le
      (min_le_left _ _) (fun a ↦ ?_) hfin fun w hw hwp ↦ ⟨chain_mem_cell.2 fun a ↦ ?_, hw⟩
    · refine (min_le_right _ _).trans_eq ?_
      ring
    · have h1 := abs_lt.1 (hwp a)
      have h2 := abs_le.1 (chain_mem_support.1 hpS a)
      rw [abs_lt]
      constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  refine ⟨hsub, (pow_pos hc0 d).trans_le hlow, ?_⟩
  set e : ℝ := min ((3 : ℝ) ^ (k + 2)) ((3 : ℝ) ^ mΞ) with he
  have hup : (volume (cube x (k + 2) ∩ cube z mΞ)).toReal ≤ e ^ d := by
    have h1 := ENNReal.toReal_mono (chain_volume_cube_ne_top x (k + 2))
      (measure_mono (μ := volume) (Set.inter_subset_left (t := cube z mΞ)))
    have h2 := ENNReal.toReal_mono (chain_volume_cube_ne_top z mΞ)
      (measure_mono (μ := volume) (Set.inter_subset_right (s := cube x (k + 2))))
    rw [chain_volume_cube] at h1 h2
    rw [he]
    rcases le_total ((3 : ℝ) ^ (k + 2)) ((3 : ℝ) ^ mΞ) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hec : e ≤ 12 * c := by
    rw [hc, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 12), he, e2]
    exact min_le_min (by linarith only [h3]) (by linarith only [hm])
  calc _ ≤ e ^ d := hup
    _ ≤ (12 * c) ^ d := pow_le_pow_left₀ (le_min (zpow_nonneg zero_le_three _) hm.le) hec d
    _ = 12 ^ d * c ^ d := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- The volume of `Ξ_l(x)` from below, uniformly in `x ∈ Ξ`. -/
theorem chain_volume_cube_inter_ge {z x : Vec d} {mΞ : ℤ} (hx : x ∈ cube z mΞ) (l : ℤ) :
    (min ((3 : ℝ) ^ l / 2) ((3 : ℝ) ^ mΞ)) ^ d ≤ (volume (cube x l ∩ cube z mΞ)).toReal := by
  have hfin : volume (cube x l ∩ cube z mΞ) ≠ ⊤ :=
    ne_top_of_le_ne_top (chain_volume_cube_ne_top _ _) (measure_mono Set.inter_subset_left)
  rw [chain_cube_eq_pi z mΞ] at hx hfin ⊢
  refine chain_volume_ge hx (r := (3 : ℝ) ^ l / 2) (by positivity)
    (le_min (by positivity) (zpow_nonneg zero_le_three _)) (min_le_left _ _)
    (fun a ↦ (min_le_right _ _).trans_eq (by ring)) hfin
    fun w hw hwp ↦ ⟨chain_mem_cube.2 hwp, hw⟩

/-- `Ξ_l(x) ⊆ Ξ_{l+1}(x)` with volume ratio at most `6^d` (`09:173`). -/
theorem chain_step_subset {z x : Vec d} {mΞ : ℤ} (hx : x ∈ cube z mΞ) (l : ℤ) :
    cube x l ∩ cube z mΞ ⊆ cube x (l + 1) ∩ cube z mΞ ∧
      (volume (cube x (l + 1) ∩ cube z mΞ)).toReal ≤
        6 ^ d * (volume (cube x l ∩ cube z mΞ)).toReal := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  have hm : (0 : ℝ) < (3 : ℝ) ^ mΞ := zpow_pos three_pos _
  have e1 : (3 : ℝ) ^ (l + 1) = 3 * (3 : ℝ) ^ l := by
    rw [zpow_add₀ (three_ne_zero' ℝ), zpow_one, mul_comm]
  have hsub : cube x l ∩ cube z mΞ ⊆ cube x (l + 1) ∩ cube z mΞ := by
    rintro w ⟨hw, hwΞ⟩
    refine ⟨chain_mem_cube.2 fun a ↦ (chain_mem_cube.1 hw a).trans ?_, hwΞ⟩
    rw [e1]
    linarith only [h3]
  refine ⟨hsub, ?_⟩
  set c : ℝ := min ((3 : ℝ) ^ l / 2) ((3 : ℝ) ^ mΞ) with hc
  have hlow : c ^ d ≤ (volume (cube x l ∩ cube z mΞ)).toReal := chain_volume_cube_inter_ge hx l
  set e : ℝ := min ((3 : ℝ) ^ (l + 1)) ((3 : ℝ) ^ mΞ) with he
  have hup : (volume (cube x (l + 1) ∩ cube z mΞ)).toReal ≤ e ^ d := by
    have h1 := ENNReal.toReal_mono (chain_volume_cube_ne_top x (l + 1))
      (measure_mono (μ := volume) (Set.inter_subset_left (t := cube z mΞ)))
    have h2 := ENNReal.toReal_mono (chain_volume_cube_ne_top z mΞ)
      (measure_mono (μ := volume) (Set.inter_subset_right (s := cube x (l + 1))))
    rw [chain_volume_cube] at h1 h2
    rw [he]
    rcases le_total ((3 : ℝ) ^ (l + 1)) ((3 : ℝ) ^ mΞ) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have hec : e ≤ 6 * c := by
    rw [hc, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 6), he, e1]
    exact min_le_min (by linarith only [h3]) (by linarith only [hm])
  calc _ ≤ e ^ d := hup
    _ ≤ (6 * c) ^ d := pow_le_pow_left₀ (le_min (zpow_nonneg zero_le_three _) hm.le) hec d
    _ = 6 ^ d * c ^ d := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- A box `B ⊆ Ξ` of scale `i` lies in `Ξ_{i+1}(x)` for every `x ∈ B`, with volume ratio at most
`12^d` (`09:182`). -/
theorem chain_box_subset {z x : Vec d} {mΞ i : ℤ} {B : Set (Vec d)} (hB : IsBox B i)
    (hBΞ : B ⊆ cube z mΞ) (hx : x ∈ B) :
    B ⊆ cube x (i + 1) ∩ cube z mΞ ∧
      (volume (cube x (i + 1) ∩ cube z mΞ)).toReal ≤ 12 ^ d * (volume B).toReal := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ i := zpow_pos three_pos _
  have e1 : (3 : ℝ) ^ (i + 1) = 3 * (3 : ℝ) ^ i := by
    rw [zpow_add₀ (three_ne_zero' ℝ), zpow_one, mul_comm]
  obtain ⟨a, b, rfl, hab⟩ := hB
  have hsub : (Set.univ.pi fun k ↦ Set.Ioo (a k) (b k)) ⊆ cube x (i + 1) ∩ cube z mΞ := by
    refine fun w hw ↦ ⟨chain_mem_cube.2 fun k ↦ ?_, hBΞ hw⟩
    have h1 := hw k (Set.mem_univ k)
    have h2 := hx k (Set.mem_univ k)
    have h4 := (hab k).2
    rw [e1, abs_lt]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h4, h3]
  refine ⟨hsub, ?_⟩
  have h1 := ENNReal.toReal_mono (chain_volume_cube_ne_top x (i + 1))
    (measure_mono (μ := volume) (Set.inter_subset_left (t := cube z mΞ)))
  rw [chain_volume_cube] at h1
  refine h1.trans ?_
  have hpos : ∀ k, a k ≤ b k := fun k ↦ by linarith only [(hab k).1, h3]
  rw [Real.volume_pi_Ioo_toReal hpos]
  have hlow : ((3 : ℝ) ^ i / 4) ^ d ≤ ∏ k, (b k - a k) := by
    refine le_trans (le_of_eq ?_)
      (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k _ ↦ (hab k).1)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlow (by positivity))
  rw [← mul_pow, e1]
  congr 1
  ring

end AnomalousScaling.TwoLevel
