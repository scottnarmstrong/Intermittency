module

public import AnomalousScaling.Model.Core.Structure
public import AnomalousScaling.Prelim.Defs.Rotation
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import AnomalousScaling.Prelim.PerturbSum.Estimate

/-!
# Dilution on rotated cubes (`l.pre.perturb` (c))

AZ `sections/05-preliminaries.tex:160-166`: the abstract subdivision estimate
`AnomalousScaling.PerturbSum.perturbation_dilution` applied to the triadic subcubes of a rotated cube.
-/

public section

open Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal NNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

/-- The indices `z` with `3^{l-n} z ∈ □_l`: `|z_i| ≤ (3^n - 1)/2`. -/
private def subdivisionIndex (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(((3 : ℤ) ^ n - 1) / 2)) (((3 : ℤ) ^ n - 1) / 2)

private theorem mem_subdivisionIndex {n : ℕ} {z : Fin d → ℤ} :
    z ∈ subdivisionIndex d n ↔ ∀ i, -(3 : ℤ) ^ n < 2 * z i ∧ 2 * z i < (3 : ℤ) ^ n := by
  have hodd : (3 : ℤ) ^ n % 2 = 1 := Int.odd_iff.1 (Odd.pow (by decide))
  simp only [subdivisionIndex, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun i ↦ by lia

private theorem cellIndex_eq_subdivisionIndex (l : ℤ) (n : ℕ) :
    cellIndex d (l - n) l = ↑(subdivisionIndex d n) := by
  ext z
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (l - n) := zpow_pos three_pos _
  have hl : (3 : ℝ) ^ l = (3 : ℝ) ^ (l - n) * (3 : ℝ) ^ n := by
    rw [← zpow_natCast (3 : ℝ) n, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]
  simp only [cellIndex, Set.mem_ofPred_eq, mem_openCubeSet_originCube_iff, Finset.mem_coe,
    mem_subdivisionIndex, Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun i ↦ and_congr ?_ ?_
  · rw [← Int.cast_lt (R := ℝ), hl,
      show -(1 / 2) * ((3 : ℝ) ^ (l - n) * 3 ^ n) = (3 : ℝ) ^ (l - n) * (-(3 ^ n) / 2) by ring,
      mul_lt_mul_iff_right₀ h3]
    push_cast
    constructor <;> intro h <;> linarith only [h]
  · rw [← Int.cast_lt (R := ℝ), hl,
      show 1 / 2 * ((3 : ℝ) ^ (l - n) * 3 ^ n) = (3 : ℝ) ^ (l - n) * (3 ^ n / 2) by ring,
      mul_lt_mul_iff_right₀ h3]
    push_cast
    constructor <;> intro h <;> linarith only [h]

/-- The centre `x + 3^k z` of a subcube. -/
private noncomputable def subCentre (x : Vec d) (k : ℤ) (z : Fin d → ℤ) : Vec d :=
  x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)

/-- Centre and scale of the `3^d` children of the cube with centre `q.1` and scale `q.2`. -/
private noncomputable def subChildren (q : Vec d × ℤ) : Finset (Vec d × ℤ) :=
  open Classical in
  (Finset.univ : Finset (Fin d → Fin 3)).image fun w ↦
    (subCentre q.1 (q.2 - 1) fun i ↦ (w i : ℤ) - 1, q.2 - 1)

/-- Centres and scales of the subcubes at depth `n`. -/
private noncomputable def subLevel (x : Vec d) (l : ℤ) (n : ℕ) : Finset (Vec d × ℤ) :=
  open Classical in
  (subdivisionIndex d n).image fun z ↦ (subCentre x (l - n) z, l - n)

private theorem subCentre_subCentre (x : Vec d) (k : ℤ) (z w : Fin d → ℤ) :
    subCentre (subCentre x k z) (k - 1) w = subCentre x (k - 1) fun i ↦ 3 * z i + w i := by
  have h : (3 : ℝ) ^ k = (3 : ℝ) ^ (k - 1) * 3 := by
    rw [← zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), sub_add_cancel]
  funext i
  simp only [subCentre, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h]
  push_cast
  ring

private theorem subCentre_injective (x : Vec d) (k : ℤ) : Function.Injective (subCentre x k) := by
  intro z w h
  funext i
  have hi := congrFun h i
  simp only [subCentre, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at hi
  exact_mod_cast mul_left_cancel₀ (zpow_ne_zero k (by norm_num : (3 : ℝ) ≠ 0)) hi

private theorem card_subChildren (q : Vec d × ℤ) : (subChildren q).card = 3 ^ d := by
  rw [subChildren, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  intro v w h
  have h' := subCentre_injective _ _ (Prod.mk.inj h).1
  funext i
  have := congrFun h' i
  exact Fin.ext (by lia)

private theorem subLevel_zero (x : Vec d) (l : ℤ) : subLevel x l 0 = {(x, l)} := by
  have h0 : subdivisionIndex d 0 = {0} := by
    ext z
    rw [mem_subdivisionIndex, Finset.mem_singleton, funext_iff]
    exact forall_congr' fun i ↦ by simp only [pow_zero, Pi.zero_apply]; lia
  have hc : subCentre x l 0 = x := funext fun i ↦ by simp [subCentre]
  simp [subLevel, h0, hc]

private theorem subChildren_subCentre (x : Vec d) (l : ℤ) (n : ℕ) (z : Fin d → ℤ)
    (q : Vec d × ℤ) :
    q ∈ subChildren (subCentre x (l - n) z, l - n) ↔
      ∃ w : Fin d → Fin 3, (subCentre x (l - (n + 1 : ℕ)) fun i ↦ 3 * z i + ((w i : ℤ) - 1),
        l - (n + 1 : ℕ)) = q := by
  have hk : l - (n : ℤ) - 1 = l - (n + 1 : ℕ) := by push_cast; ring
  simp only [subChildren, Finset.mem_image, Finset.mem_univ, true_and, subCentre_subCentre]
  rw [hk]

private theorem subLevel_succ [DecidableEq (Vec d × ℤ)] (x : Vec d) (l : ℤ) (n : ℕ) :
    subLevel x l (n + 1) = (subLevel x l n).biUnion subChildren := by
  ext q
  simp only [subLevel, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_subdivisionIndex] at hu
    have hpow : (3 : ℤ) ^ (n + 1) = 3 * 3 ^ n := by ring
    have hodd : (3 : ℤ) ^ n % 2 = 1 := Int.odd_iff.1 (Odd.pow (by decide))
    refine ⟨_, ⟨fun i ↦ (u i + 1) / 3, mem_subdivisionIndex.2 fun i ↦ ?_, rfl⟩,
      (subChildren_subCentre ..).2 ⟨fun i ↦ ⟨((u i + 1) % 3).toNat, by lia⟩, ?_⟩⟩
    · have := hu i
      lia
    · refine congrArg (fun v ↦ (subCentre x _ v, _)) (funext fun i ↦ ?_)
      change 3 * ((u i + 1) / 3) + ((((u i + 1) % 3).toNat : ℤ) - 1) = u i
      lia
  · rintro ⟨_, ⟨z, hz, rfl⟩, hq⟩
    obtain ⟨w, rfl⟩ := (subChildren_subCentre ..).1 hq
    refine ⟨_, mem_subdivisionIndex.2 fun i ↦ ?_, rfl⟩
    have := mem_subdivisionIndex.1 hz i
    have hpow : (3 : ℤ) ^ (n + 1) = 3 * 3 ^ n := by ring
    have hodd : (3 : ℤ) ^ n % 2 = 1 := Int.odd_iff.1 (Odd.pow (by decide))
    have := (w i).isLt
    lia

private theorem pairwiseDisjoint_subChildren (x : Vec d) (l : ℤ) (n : ℕ) :
    (↑(subLevel x l n) : Set (Vec d × ℤ)).PairwiseDisjoint subChildren := by
  intro p hp q hq hpq
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨z', -, rfl⟩ := Finset.mem_image.1 hq
  refine Finset.disjoint_left.2 fun r hr hr' ↦ hpq ?_
  obtain ⟨w, rfl⟩ := (subChildren_subCentre ..).1 hr
  obtain ⟨w', h⟩ := (subChildren_subCentre ..).1 hr'
  have h' := subCentre_injective _ _ (Prod.mk.inj h).1
  have : z = z' := funext fun i ↦ by
    have := congrFun h' i
    have := (w i).isLt
    have := (w' i).isLt
    lia
  rw [this]

private theorem triadicSubcubes_eq_image (R : Mat d) (x : Vec d) (l : ℤ) (n : ℕ) :
    triadicSubcubes R x l (l - n) =
      (fun q : Vec d × ℤ ↦ rotCube R q.1 q.2) '' ↑(subLevel x l n) := by
  ext Q
  simp only [triadicSubcubes, Set.mem_ofPred_eq, cellIndex_eq_subdivisionIndex, Finset.mem_coe,
    subLevel, Finset.coe_image, Set.image_image, Set.mem_image, subCentre, eq_comm]

/-- Cubes of side at least `3^{c-2}` of a lattice which come within a distance `≤ ρ 3^c` of a fixed
point are boundedly many. -/
private theorem card_filter_subLevel_le (T : Set (Vec d × ℤ)) [DecidablePred (· ∈ T)]
    {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x o : Vec d) {l c : ℤ} {n : ℕ}
    (hn : c - 2 ≤ l - n) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hT : ∀ q ∈ T, ∃ u ∈ rotCube R q.1 q.2, vecNorm (u - o) ≤ ρ * (3 : ℝ) ^ c) :
    ((subLevel x l n).filter (· ∈ T)).card ≤ (2 * ⌈9 * ρ + 1 / 2⌉₊ + 1) ^ d := by
  classical
  set k : ℤ := l - n with hk
  set L : ℕ := ⌈9 * ρ + 1 / 2⌉₊ with hL
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  set t : Fin d → ℝ := fun i ↦ (matVecMul (matTranspose R) o i - x i) / (3 : ℝ) ^ k with ht
  have hsub : (subLevel x l n).filter (· ∈ T) ⊆
      (Fintype.piFinset fun i ↦ Finset.Icc (⌊t i⌋ - L) (⌊t i⌋ + L)).image
        fun z ↦ (subCentre x k z, k) := by
    intro q hq
    obtain ⟨hq, hqT⟩ := Finset.mem_filter.1 hq
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hq
    refine Finset.mem_image.2 ⟨z, Fintype.mem_piFinset.2 fun i ↦ ?_, rfl⟩
    obtain ⟨u, ⟨v, ⟨a, ha, rfl⟩, rfl⟩, hu⟩ := hT _ hqT
    rw [mem_openCubeSet_originCube_iff] at ha
    set p := subCentre x k z with hp
    have hrot : vecNorm (p + a - matVecMul (matTranspose R) o) ≤ ρ * (3 : ℝ) ^ c := by
      refine le_of_eq_of_le ?_ hu
      rw [← vecNorm_matVecMul_orthogonal hR (p + a - _)]
      refine congrArg vecNorm ?_
      change R.mulVec (p + a - matVecMul (matTranspose R) o) = R.mulVec (p + a) - o
      rw [Matrix.mulVec_sub]
      exact congrArg _ (matVecMul_matVecMul_transpose hR o)
    have hcoord : |p i + a i - matVecMul (matTranspose R) o i| ≤ ρ * (3 : ℝ) ^ c :=
      (PiLp.norm_apply_le (WithLp.toLp 2 (p + a - matVecMul (matTranspose R) o)) i).trans hrot
    have hc : (3 : ℝ) ^ c ≤ 9 * (3 : ℝ) ^ k := by
      refine (zpow_le_zpow_right₀ (by norm_num) (show c ≤ k + 2 by lia)).trans_eq ?_
      rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      norm_num [mul_comm]
    have hzt : |(z i : ℝ) - t i| ≤ 9 * ρ + 1 / 2 := by
      have hpi : p i = x i + (3 : ℝ) ^ k * z i := rfl
      have heq : (z i : ℝ) - t i =
          (p i - matVecMul (matTranspose R) o i) / (3 : ℝ) ^ k := by
        rw [ht, hpi]
        field_simp
        ring
      rw [heq, abs_div, abs_of_pos h3, div_le_iff₀ h3]
      have hai : |a i| ≤ 1 / 2 * (3 : ℝ) ^ k :=
        abs_le.2 ⟨by linarith only [(ha i).1], (ha i).2.le⟩
      calc |p i - matVecMul (matTranspose R) o i|
          = |(p i + a i - matVecMul (matTranspose R) o i) - a i| := by congr 1; ring
        _ ≤ |p i + a i - matVecMul (matTranspose R) o i| + |a i| := abs_sub _ _
        _ ≤ ρ * (9 * (3 : ℝ) ^ k) + 1 / 2 * (3 : ℝ) ^ k :=
            add_le_add (hcoord.trans (mul_le_mul_of_nonneg_left hc hρ)) hai
        _ = (9 * ρ + 1 / 2) * (3 : ℝ) ^ k := by ring
    have hzL := abs_le.1 (hzt.trans (Nat.le_ceil _))
    rw [← hL] at hzL
    have h1 := Int.floor_le (t i)
    have h2 := Int.lt_floor_add_one (t i)
    rw [Finset.mem_Icc]
    constructor
    · have : ((⌊t i⌋ - L : ℤ) : ℝ) ≤ (z i : ℝ) := by
        push_cast
        linarith only [hzL.1, h1]
      exact_mod_cast this
    · have : (z i : ℝ) < ((⌊t i⌋ + L + 1 : ℤ) : ℝ) := by
        push_cast
        linarith only [hzL.2, h2]
      exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq ?_)
  rw [Fintype.card_piFinset]
  have hcard : ∀ m : ℤ, (Finset.Icc (m - L) (m + L)).card = 2 * L + 1 := fun m ↦ by
    rw [Int.card_Icc]
    lia
  simp only [hcard, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **`l.pre.perturb` (c)** (`05:160-166`). `M ≥ 0` is subadditive on rotated cubes,
`W = R(x + □_l)`, and `Nset` lies in the `C_N √d 3^c`-neighbourhood of the rotated cube
`S(y + □_c)`. Here `n = l - k`; `near n = N_k`, `far n = F_k`. -/
theorem rotCube_dilution (d : ℕ) (hd : 2 ≤ d) (C_N : ℝ) (hC_N : 1 ≤ C_N) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ M : Set (Vec d) → ℝ≥0,
      (∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ (x : Vec d) (k : ℤ),
        M (rotCube R x k) ≤ (∑ᶠ Q' ∈ triadicSubcubes R x k (k - 1), M Q') / 3 ^ d) →
      ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ (x : Vec d) (l : ℤ) (s : ℝ), 0 < s → s ≤ 1 / 4 →
        ∀ c ≤ l, ∀ S ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ (y : Vec d) (Nset : Set (Vec d)),
          (∀ u ∈ Nset, ∃ v ∈ rotCube S y c, vecNorm (u - v) ≤ C_N * Real.sqrt d * (3 : ℝ) ^ c) →
          let r := (3 : ℝ≥0) ^ (-2 * s)
          let w := fun n : ℕ ↦ (1 - r) * r ^ n
          let near := fun n : ℕ ↦
            sSup (M '' {Q' | Q' ∈ triadicSubcubes R x l (l - n) ∧ (Q' ∩ Nset).Nonempty})
          let far := fun n : ℕ ↦
            sSup (M '' {Q' | Q' ∈ triadicSubcubes R x l (l - n) ∧ ¬(Q' ∩ Nset).Nonempty})
          let E_M := (∑' n, (↑(w n * max (near n) (far n)) : ℝ≥0∞)) ^ (1 / 2 : ℝ)
          let F := (∑' n, (↑(w n * far n) : ℝ≥0∞)) ^ (1 / 2 : ℝ)
          let Nstar := (∑' n : ℕ, (↑(w (n + 2) * near (n + ((l - c).toNat + 2))) : ℝ≥0∞)) ^
            (1 / 2 : ℝ)
          F ≤ E_M ∧ E_M ≤ (C : ℝ≥0∞) * (F + (3 : ℝ≥0∞) ^ (-s * ((l : ℝ) - c)) * Nstar) := by
  classical
  set ρ : ℝ := (C_N + 1 / 2) * Real.sqrt d with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg (by linarith only [hC_N]) (Real.sqrt_nonneg _)
  set B : ℕ := (2 * ⌈9 * ρ + 1 / 2⌉₊ + 1) ^ d with hB
  have hB1 : (1 : ℝ≥0) ≤ (B : ℝ≥0) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  obtain ⟨C, hC, H⟩ := PerturbSum.perturbation_dilution d hd (B : ℝ≥0) hB1
  refine ⟨C, hC, fun M hM R hR x l s hs hs' c hcl S hS y Nset hNset ↦ ?_⟩
  set f : Vec d × ℤ → Set (Vec d) := fun q ↦ rotCube R q.1 q.2 with hf
  set T : Set (Vec d × ℤ) := {q | (f q ∩ Nset).Nonempty} with hT
  have hsubadd : ∀ q : Vec d × ℤ, M (f q) ≤ (∑ q' ∈ subChildren q, M (f q')) / 3 ^ d := by
    intro q
    have h1 : triadicSubcubes R q.1 q.2 (q.2 - 1) = ↑((subChildren q).image f) := by
      have h := triadicSubcubes_eq_image R q.1 q.2 1
      rw [subLevel_succ, subLevel_zero, Finset.singleton_biUnion] at h
      rw [Finset.coe_image]
      exact_mod_cast h
    refine (hM R hR q.1 q.2).trans (div_le_div_of_nonneg_right ?_ zero_le)
    rw [h1, finsum_mem_coe_finset]
    exact Finset.sum_image_le_of_nonneg fun _ _ ↦ zero_le
  -- the subcubes meeting the neighbourhood are boundedly many at the scales `≥ c - 2`
  have hcount : ∀ n ≤ (l - c).toNat + 2,
      ((((subLevel x l n).filter (· ∈ T)).card : ℕ) : ℝ≥0) ≤ (B : ℝ≥0) := by
    intro n hn
    refine Nat.cast_le.2 (card_filter_subLevel_le T (c := c) hR x (matVecMul S y) (by lia) hρ0 ?_)
    rintro q ⟨u, huq, huN⟩
    obtain ⟨v, ⟨v', ⟨b, hb, rfl⟩, rfl⟩, huv⟩ := hNset u huN
    refine ⟨u, huq, ?_⟩
    rw [mem_openCubeSet_originCube_iff] at hb
    have h3c : (0 : ℝ) < (3 : ℝ) ^ c := zpow_pos three_pos _
    have hbn : vecNorm b ≤ Real.sqrt d * (1 / 2 * (3 : ℝ) ^ c) := by
      refine (sq_le_sq₀ (vecNorm_nonneg _) (by positivity)).1 ?_
      rw [Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg d)]
      have h : ∀ i, b i * b i ≤ (1 / 2 * (3 : ℝ) ^ c) ^ 2 := fun i ↦ by
        rw [← sq]
        exact sq_le_sq' (by linarith only [(hb i).1]) (hb i).2.le
      calc vecNormSq b = ∑ i, b i * b i := rfl
        _ ≤ ∑ _i : Fin d, (1 / 2 * (3 : ℝ) ^ c) ^ 2 := Finset.sum_le_sum fun i _ ↦ h i
        _ = d * (1 / 2 * (3 : ℝ) ^ c) ^ 2 := by simp
    have hsplit : u - matVecMul S y =
        (u - matVecMul S (y +ᵥ b)) + matVecMul S b := by
      have : matVecMul S (y +ᵥ b) = matVecMul S y + matVecMul S b := Matrix.mulVec_add S y b
      rw [this]
      abel
    have htri : vecNorm (u - matVecMul S y) ≤
        vecNorm (u - matVecMul S (y +ᵥ b)) + vecNorm (matVecMul S b) := by
      rw [hsplit]
      exact norm_add_le (WithLp.toLp 2 (u - matVecMul S (y +ᵥ b)))
        (WithLp.toLp 2 (matVecMul S b))
    rw [vecNorm_matVecMul_orthogonal hS] at htri
    refine htri.trans ((add_le_add huv hbn).trans_eq ?_)
    rw [hρ]
    ring
  have hsup : ∀ (n : ℕ) (P : Set (Vec d) → Prop),
      ((subLevel x l n).filter fun q ↦ P (f q)).sup (fun q ↦ M (f q)) =
        sSup (M '' {Q' | Q' ∈ triadicSubcubes R x l (l - n) ∧ P Q'}) := by
    intro n P
    have h : M '' {Q' | Q' ∈ triadicSubcubes R x l (l - n) ∧ P Q'} =
        ↑(((subLevel x l n).filter fun q ↦ P (f q)).image fun q ↦ M (f q)) := by
      rw [triadicSubcubes_eq_image, Finset.coe_image, Finset.coe_filter]
      ext m
      constructor
      · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hP⟩, rfl⟩
        exact ⟨q, ⟨hq, hP⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hP⟩, rfl⟩
        exact ⟨f q, ⟨⟨q, hq, rfl⟩, hP⟩, rfl⟩
    rw [h]
    rcases ((subLevel x l n).filter fun q ↦ P (f q)).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sup_empty, Finset.image_empty, Finset.coe_empty, csSup_empty]
    · rw [← Finset.sup'_eq_sup hne, Finset.sup'_eq_csSup_image, Finset.coe_image]
  have key := H subChildren card_subChildren (fun q ↦ M (f q)) hsubadd (x, l) l (subLevel x l)
    (subLevel_zero x l) (subLevel_succ x l) (pairwiseDisjoint_subChildren x l) s hs hs' c hcl T
    hcount
  have hnear : ∀ n, ((subLevel x l n).filter (· ∈ T)).sup (fun q ↦ M (f q)) =
      sSup (M '' {Q' | Q' ∈ triadicSubcubes R x l (l - n) ∧ (Q' ∩ Nset).Nonempty}) :=
    fun n ↦ by
      convert hsup n (fun Q' ↦ (Q' ∩ Nset).Nonempty) using 3
      rfl
  have hfar : ∀ n, ((subLevel x l n).filter (· ∉ T)).sup (fun q ↦ M (f q)) =
      sSup (M '' {Q' | Q' ∈ triadicSubcubes R x l (l - n) ∧ ¬(Q' ∩ Nset).Nonempty}) :=
    fun n ↦ by
      convert hsup n (fun Q' ↦ ¬(Q' ∩ Nset).Nonempty) using 3
      rfl
  simpa only [hnear, hfar] using key

end AnomalousScaling
