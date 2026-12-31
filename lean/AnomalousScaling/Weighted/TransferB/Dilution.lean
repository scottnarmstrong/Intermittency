module

public import AnomalousScaling.Root.Defs.Canonical
public import AnomalousScaling.Frozen.Defs.triadicSubcubes
public import AnomalousScaling.Prelim.Defs.Weighted
public import AnomalousScaling.Prelim.Shared.Subdivision
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.Defs.Subdivision
import AnomalousScaling.Weighted.Defs.Window

/-!
# One top cube seen from a child

AZ `sections/08-weighted.tex:427-432`: Lemma `l.pre.perturb`(c) applied to a top cube of a
canonical error, with the neighbourhood `N_{ρ₂}(v)` of a child `v`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal NNReal Pointwise

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

variable {d : ℕ}

/-- The weight `(1 - 3^{-2s}) 3^{-2sn}` of the `n`-th scale below the top. -/
@[expose] noncomputable def transferWeight (s : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - (3 : ℝ) ^ (-(2 * s))) * (3 : ℝ) ^ (-(2 * s) * (n : ℝ)))

/-- A translate of a rotated cube is a rotated cube. -/
theorem vadd_rotCube {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (a x : Vec d)
    (k : ℤ) : a +ᵥ rotCube R x k = rotCube R (matVecMul (matTranspose R) a + x) k := by
  have h : rotCube R (matVecMul (matTranspose R) a + x) k =
      matVecMul R (matVecMul (matTranspose R) a) +ᵥ rotCube R x k := by
    rw [rotCube, rotCube, cube, cube, ← vadd_vadd]
    exact Set.image_vadd_distrib R.mulVecLin _ _
  rw [h, matVecMul_matVecMul_transpose hR]

private theorem transferB_vadd_subcubes {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (a x : Vec d) (k j : ℤ) :
    triadicSubcubes R (matVecMul (matTranspose R) a + x) k j =
      (fun Q ↦ a +ᵥ Q) '' triadicSubcubes R x k j := by
  ext Q
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, ⟨z, hz, rfl⟩, by simp only [vadd_rotCube hR, add_assoc]⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by simp only [vadd_rotCube hR, add_assoc]⟩

theorem finite_triadicSubcubes (R : Mat d) (x : Vec d) {j k : ℤ} (hj : j ≤ k) :
    (triadicSubcubes R x k j).Finite :=
  ((finite_cellIndex_window hj).image
    fun z : Fin d → ℤ ↦ rotCube R (x + (3 : ℝ) ^ j • fun i ↦ (z i : ℝ)) j).subset
      fun _ ⟨z, hz, h⟩ ↦ ⟨z, hz, h.symm⟩

private theorem transferB_scale_le [NeZero d] {R S : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hS : S ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x y : Vec d} {j k : ℤ} (h : rotCube R x j ⊆ rotCube S y k) : j ≤ k := by
  have hm := ENNReal.toReal_mono (rotCube_isDomain hS y k).2.1.measure_lt_top.ne
    (measure_mono (μ := volume) h)
  rw [volume_toReal_rotCube hR, volume_toReal_rotCube hS,
    pow_le_pow_iff_left₀ (zpow_nonneg zero_le_three _) (zpow_nonneg zero_le_three _)
      (NeZero.ne d)] at hm
  exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 3)).1 hm

/-- A cube of the subcube tree of `R(□_t)`, however written, has the scale of its level, and its
subcubes are again in the tree. -/
private theorem transferB_tree [NeZero d] {R R' : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hR' : R' ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {t j k : ℤ} (hk : k ≤ t) (h : rotCube R' x j ∈ triadicSubcubes R 0 t k) :
    j = k ∧ ∀ m ≤ j, triadicSubcubes R' x j m ⊆ triadicSubcubes R 0 t m := by
  have hjk : j = k := by
    obtain ⟨z, -, hz⟩ := h
    exact le_antisymm (transferB_scale_le hR' hR hz.le) (transferB_scale_le hR hR' hz.ge)
  subst hjk
  refine ⟨rfl, fun m hm ↦ ?_⟩
  have h' := isSubdivisionClosed_subcubeFamily hR 0 t j R' hR' x
    (by rwa [subcubeFamily, ite_eq_left hk]) m hm
  rwa [subcubeFamily, ite_eq_left (hm.trans hk)] at h'

private theorem transferB_coe_weight {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (((1 - (3 : ℝ≥0) ^ (-2 * s)) * ((3 : ℝ≥0) ^ (-2 * s)) ^ n : ℝ≥0) : ℝ≥0∞) =
      transferWeight s n := by
  have h1 : (3 : ℝ≥0) ^ (-2 * s) ≤ 1 :=
    NNReal.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [hs])
  rw [transferWeight, ENNReal.ofReal]
  congr 1
  refine NNReal.eq ?_
  rw [Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num) (by linarith only [hs]))) (Real.rpow_nonneg zero_le_three _)),
    NNReal.coe_mul, NNReal.coe_sub h1, NNReal.coe_pow, NNReal.coe_one, NNReal.coe_rpow,
    NNReal.coe_ofNat, ← Real.rpow_mul_natCast zero_le_three, neg_mul]

/-- **`l.pre.perturb`(c) on a top cube `R(y + □_t)` of a window, seen from `v`** (`08:427-432`).
`S` is finite on the subcubes and subadditive on the rotated cubes inside the top cube, and `V k`
bounds `S` on the level-`k` cubes of `𝒜^pl_v`. -/
theorem exists_transfer_dilution (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ (v : Window d) (y : Vec d) (t : ℤ), v.scale ≤ t →
      (∃ z : Fin d → ℤ, y = (3 : ℝ) ^ (v.scale - 2) • fun i ↦ (z i : ℝ)) →
      ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → ∀ S : Set (Vec d) → ℝ≥0∞,
      (∀ k ≤ t, ∀ Q ∈ triadicSubcubes (v.rot : Mat d) y t k, S Q ≠ ∞) →
      (∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ (x : Vec d) (j : ℤ),
        rotCube R x j ⊆ rotCube (v.rot : Mat d) y t →
        S (rotCube R x j) ≤ (∑ᶠ Q ∈ triadicSubcubes R x j (j - 1), S Q) / 3 ^ d) →
      ∀ V : ℤ → ℝ≥0∞, (∀ k ≤ v.scale - 2, ∀ x ∈ v.family .pl k,
        S (rotCube (v.rot : Mat d) x k) ≤ V k) →
      (∑' n : ℕ, transferWeight s n *
          ⨆ Q ∈ triadicSubcubes (v.rot : Mat d) y t (t - n), S Q) ^ (1 / 2 : ℝ) ≤
        C * ((∑' n : ℕ, transferWeight s n *
              ⨆ Q ∈ triadicSubcubes (v.rot : Mat d) y t (t - n),
                ⨆ _ : Disjoint Q (v.nbhd (rho2 d)), S Q) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal ((3 : ℝ) ^ (-s * ((t : ℝ) - v.scale))) *
            (∑' n : ℕ, transferWeight s (n + 2) * V (v.scale - 2 - n)) ^ (1 / 2 : ℝ)) := by
  classical
  have hρ : 1 ≤ rho2 d := by
    unfold rho2
    exact le_add_of_nonneg_of_le (pow_nonneg zero_le_three _) (by norm_num)
  obtain ⟨C, hC, hdil⟩ := rotCube_dilution d hd (rho2 d) hρ
  refine ⟨C, hC, fun v y t hct hy s hs hs' S hfin hsub V hV ↦ ?_⟩
  set R : Mat d := (v.rot : Mat d) with hRdef
  have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := v.rot.2
  set T : Set (Set (Vec d)) := {Q | ∃ k ≤ t, Q ∈ triadicSubcubes R 0 t k}
  set a : Vec d := matVecMul R y with ha
  have hya : matVecMul (matTranspose R) a = y := matVecMul_transpose_matVecMul hR y
  have hshift : ∀ k : ℤ, triadicSubcubes R y t k = (fun Q ↦ a +ᵥ Q) '' triadicSubcubes R 0 t k :=
    fun k ↦ by
    rw [← transferB_vadd_subcubes hR a 0 t k, hya, add_zero]
  set M : Set (Vec d) → ℝ≥0 := fun Q ↦ if Q ∈ T then (S (a +ᵥ Q)).toNNReal else 0 with hM
  have hMfin : ∀ Q ∈ T, S (a +ᵥ Q) ≠ ∞ := fun Q hQ ↦ by
    obtain ⟨k, hk, hQk⟩ := hQ
    exact hfin k hk _ (hshift k ▸ Set.mem_image_of_mem _ hQk)
  have hMcoe : ∀ Q ∈ T, (M Q : ℝ≥0∞) = S (a +ᵥ Q) := fun Q hQ ↦ by
    rw [hM]
    simp only [ite_eq_left hQ]
    exact ENNReal.coe_toNNReal (hMfin Q hQ)
  have hMsub : ∀ R' ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∀ (x : Vec d) (k : ℤ),
      M (rotCube R' x k) ≤ (∑ᶠ Q' ∈ triadicSubcubes R' x k (k - 1), M Q') / 3 ^ d := by
    intro R' hR' x k
    by_cases hQ : rotCube R' x k ∈ T
    swap
    · simp only [hM, ite_eq_right hQ, zero_le]
    obtain ⟨j, hj, hQj⟩ := hQ
    obtain ⟨rfl, hch⟩ := transferB_tree hR hR' hj hQj
    have hsubQ := subset_of_mem_triadicSubcubes hj hQj
    have hQ : rotCube R' x k ∈ T := ⟨k, hj, hQj⟩
    have hf := finite_triadicSubcubes R' x (show k - 1 ≤ k by omega)
    have hpres : a +ᵥ rotCube R' x k = rotCube R' (matVecMul (matTranspose R') a + x) k :=
      vadd_rotCube hR' a x k
    have hin : rotCube R' (matVecMul (matTranspose R') a + x) k ⊆ rotCube R y t := by
      rw [← hpres]
      refine (Set.vadd_set_mono hsubQ).trans_eq ?_
      rw [vadd_rotCube hR, hya, add_zero]
    have h := hsub R' hR' _ k hin
    rw [← hpres, transferB_vadd_subcubes hR' a x k (k - 1),
      finsum_mem_image (AddAction.injective (β := Set (Vec d)) a).injOn,
      finsum_mem_eq_finite_toFinset_sum _ hf] at h
    rw [← ENNReal.coe_le_coe, hMcoe _ hQ, finsum_mem_eq_finite_toFinset_sum _ hf,
      ENNReal.coe_div (pow_ne_zero _ three_ne_zero), ENNReal.ofNNReal_finsetSum, ENNReal.coe_pow,
      ENNReal.coe_ofNat]
    refine h.trans_eq (congrArg (· / _) (Finset.sum_congr rfl fun Q' hQ' ↦ ?_))
    exact (hMcoe Q' ⟨k - 1, by omega, hch (k - 1) (by omega) (hf.mem_toFinset.1 hQ')⟩).symm
  set Nset : Set (Vec d) := {u | a + u ∈ v.nbhd (rho2 d)} with hNset
  have hNsub : ∀ u ∈ Nset, ∃ p ∈ rotCube R (v.centre - y) v.scale,
      vecNorm (u - p) ≤ rho2 d * Real.sqrt d * (3 : ℝ) ^ v.scale := by
    rintro u ⟨q, hq, hlt⟩
    refine ⟨-a + q, ?_, ?_⟩
    · have h : -a +ᵥ v.carrier = rotCube R (v.centre - y) v.scale := by
        rw [Window.carrier, vadd_rotCube hR, ha,
          show matVecMul (matTranspose R) (-matVecMul R y) = -y by
            rw [show matVecMul (matTranspose R) (-matVecMul R y) =
              -matVecMul (matTranspose R) (matVecMul R y) from Matrix.mulVec_neg _ _,
              matVecMul_transpose_matVecMul hR], neg_add_eq_sub]
      exact h ▸ Set.vadd_mem_vadd_set hq
    · rw [show u - (-a + q) = a + u - q by abel]
      exact hlt.le
  have key := (hdil M hMsub R hR 0 t s hs hs' v.scale hct R hR (v.centre - y) Nset hNsub).2
  have hlevel : ∀ (n : ℕ) (P : Set (Vec d) → Prop),
      ((sSup (M '' {Q | Q ∈ triadicSubcubes R 0 t (t - n) ∧ P Q}) : ℝ≥0) : ℝ≥0∞) =
        ⨆ Q ∈ triadicSubcubes R 0 t (t - n), ⨆ _ : P Q, S (a +ᵥ Q) := by
    intro n P
    have hf := finite_triadicSubcubes R 0 (show t - (n : ℤ) ≤ t by omega)
    rw [ENNReal.coe_sSup ((hf.subset fun Q hQ ↦ hQ.1).image M).bddAbove, iSup_image]
    refine (iSup_congr fun Q ↦ ?_)
    rw [iSup_and]
    exact iSup_congr fun hQ ↦ iSup_congr fun _ ↦ hMcoe Q ⟨_, by omega, hQ⟩
  have hmeet : ∀ Q : Set (Vec d), Disjoint (a +ᵥ Q) (v.nbhd (rho2 d)) ↔ ¬(Q ∩ Nset).Nonempty := by
    intro Q
    rw [Set.disjoint_left]
    constructor
    · rintro h ⟨u, hu, hun⟩
      exact h (Set.vadd_mem_vadd_set hu) hun
    · rintro h _ ⟨u, hu, rfl⟩ hun
      exact h ⟨u, hu, hun⟩
  have hbig : ∀ (n : ℕ) (f : Set (Vec d) → ℝ≥0∞),
      ⨆ Q ∈ triadicSubcubes R y t (t - n), f Q =
        ⨆ Q ∈ triadicSubcubes R 0 t (t - n), f (a +ᵥ Q) := fun n f ↦ by
    rw [hshift, iSup_image]
  have hw : ∀ (n : ℕ) (m : ℝ≥0),
      (((1 - (3 : ℝ≥0) ^ (-2 * s)) * ((3 : ℝ≥0) ^ (-2 * s)) ^ n * m : ℝ≥0) : ℝ≥0∞) =
        transferWeight s n * (m : ℝ≥0∞) := fun n m ↦ by
    rw [ENNReal.coe_mul, transferB_coe_weight hs]
  simp only [hw] at key
  have hfar : ∀ n : ℕ,
      ((sSup (M '' {Q | Q ∈ triadicSubcubes R 0 t (t - n) ∧ ¬(Q ∩ Nset).Nonempty}) : ℝ≥0) :
          ℝ≥0∞) =
        ⨆ Q ∈ triadicSubcubes R y t (t - n), ⨆ _ : Disjoint Q (v.nbhd (rho2 d)), S Q := by
    intro n
    rw [hlevel n fun Q ↦ ¬(Q ∩ Nset).Nonempty, hbig n]
    exact iSup_congr fun Q ↦ iSup_congr fun _ ↦ iSup_congr_Prop (hmeet Q).symm fun _ ↦ rfl
  have hall : ∀ n : ℕ, ⨆ Q ∈ triadicSubcubes R y t (t - n), S Q ≤
      ((max (sSup (M '' {Q | Q ∈ triadicSubcubes R 0 t (t - n) ∧ (Q ∩ Nset).Nonempty}))
        (sSup (M '' {Q | Q ∈ triadicSubcubes R 0 t (t - n) ∧ ¬(Q ∩ Nset).Nonempty})) : ℝ≥0) :
          ℝ≥0∞) := by
    intro n
    rw [ENNReal.coe_max, hlevel n fun Q ↦ (Q ∩ Nset).Nonempty,
      hlevel n fun Q ↦ ¬(Q ∩ Nset).Nonempty, hbig n]
    refine iSup₂_le fun Q hQ ↦ ?_
    by_cases h : (Q ∩ Nset).Nonempty
    · exact le_max_of_le_left (le_iSup₂_of_le Q hQ (le_iSup_of_le h le_rfl))
    · exact le_max_of_le_right (le_iSup₂_of_le Q hQ (le_iSup_of_le h le_rfl))
  have hnear : ∀ n : ℕ,
      ((sSup (M '' {Q | Q ∈ triadicSubcubes R 0 t (t - ((n + ((t - v.scale).toNat + 2) : ℕ) : ℤ)) ∧
          (Q ∩ Nset).Nonempty}) : ℝ≥0) : ℝ≥0∞) ≤ V (v.scale - 2 - n) := by
    intro n
    rw [hlevel _ fun Q ↦ (Q ∩ Nset).Nonempty]
    have hk : t - ((n + ((t - v.scale).toNat + 2) : ℕ) : ℤ) = v.scale - 2 - n := by
      push_cast
      rw [Int.toNat_of_nonneg (sub_nonneg.2 hct)]
      ring
    rw [hk]
    refine iSup₂_le fun Q hQ ↦ iSup_le fun hmeets ↦ ?_
    set k := v.scale - 2 - (n : ℤ) with hkdef
    have hk2 : k ≤ v.scale - 2 := by omega
    have hmem : a +ᵥ Q ∈ triadicSubcubes R y t k := hshift k ▸ Set.mem_image_of_mem _ hQ
    obtain ⟨z, -, hz⟩ := hmem
    rw [hz]
    refine hV k hk2 _ ?_
    -- the cube is a triadic cube inside a triadic cube of scale `c - 2` which is near `v`
    obtain ⟨z₀, hz₀⟩ := hy
    obtain ⟨m, hm⟩ := Int.le.dest hk2
    set u : Fin d → ℤ := fun i ↦ 3 ^ m * z₀ i + z i with hu
    set o : Fin d → ℤ := fun i ↦ (u i + 3 ^ m / 2) / 3 ^ m with ho
    have h3 : (3 : ℝ) ^ (v.scale - 2) = (3 : ℝ) ^ k * 3 ^ m := by
      rw [← hm, zpow_add₀ three_ne_zero, zpow_natCast]
    have hx : y + ((3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) = (3 : ℝ) ^ k • fun i ↦ (u i : ℝ) := by
      funext i
      simp only [hz₀, h3, hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    have hpar : cube (y + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k ⊆
        cube ((3 : ℝ) ^ (v.scale - 2) • fun i ↦ (o i : ℝ)) (v.scale - 2) := by
      rw [hx]
      intro p hp
      refine rootNear_mem_cube_iff.2 fun i ↦ ?_
      have h1 := rootNear_mem_cube_iff.1 hp i
      have hodd : (3 : ℤ) ^ m % 2 = 1 := Int.odd_iff.1 (Odd.pow (by decide))
      have hpos : (0 : ℤ) < 3 ^ m := pow_pos (by norm_num) _
      have e := Int.mul_ediv_add_emod (u i + 3 ^ m / 2) (3 ^ m)
      have m1 := Int.emod_nonneg (u i + 3 ^ m / 2) hpos.ne'
      have m2 := Int.emod_lt_of_pos (u i + 3 ^ m / 2) hpos
      have hz1 : 2 * |u i - 3 ^ m * o i| ≤ 3 ^ m - 1 := by
        have : |u i - 3 ^ m * o i| ≤ 3 ^ m / 2 := by
          simp only [ho]
          rw [abs_le]
          constructor <;> omega
        omega
      have hz2 : 2 * |(u i : ℝ) - 3 ^ m * (o i : ℝ)| ≤ 3 ^ m - 1 := by exact_mod_cast hz1
      have h3k : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
      simp only [Pi.smul_apply, smul_eq_mul, h3] at h1 ⊢
      have h4 := mul_le_mul_of_nonneg_left hz2 h3k.le
      have h5 : |(3 : ℝ) ^ k * (u i : ℝ) - (3 : ℝ) ^ k * 3 ^ m * (o i : ℝ)| =
          (3 : ℝ) ^ k * |(u i : ℝ) - 3 ^ m * (o i : ℝ)| := by
        rw [← abs_of_pos h3k, ← abs_mul, abs_of_pos h3k]
        congr 1
        ring
      have h6 := abs_sub_le (p i) ((3 : ℝ) ^ k * (u i : ℝ)) ((3 : ℝ) ^ k * 3 ^ m * (o i : ℝ))
      rw [h5] at h6
      linarith only [h1, h4, h6]
    refine ⟨hk2, ⟨u, hx⟩, o, hpar, ?_⟩
    obtain ⟨w, hw, hwn⟩ := hmeets
    have haw : a + w ∈ rotCube R (y + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k := by
      rw [← hz]
      exact Set.vadd_mem_vadd_set hw
    exact ⟨a + w, Set.image_mono hpar haw, hwn⟩
  have h3 : (3 : ℝ≥0∞) ^ (-s * ((t : ℝ) - v.scale)) =
      ENNReal.ofReal ((3 : ℝ) ^ (-s * ((t : ℝ) - v.scale))) := by
    rw [← ENNReal.ofReal_rpow_of_pos three_pos, ENNReal.ofReal_ofNat]
  rw [h3] at key
  simp only [hfar] at key
  refine le_trans (ENNReal.rpow_le_rpow (ENNReal.tsum_le_tsum fun n ↦
    mul_le_mul_right (hall n) _) (by norm_num)) (key.trans ?_)
  exact mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (ENNReal.rpow_le_rpow
    (ENNReal.tsum_le_tsum fun n ↦ mul_le_mul_right (hnear n) _) (by norm_num)) _)) _

end AnomalousScaling.Weighted
