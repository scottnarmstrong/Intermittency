module

public import IntermittentField.Inviscid.Selection.Support
import IntermittentField.Second.Frac.Energy

/-!
# The index set of the cells and its size (07:96, Step 3)

`I_j` is the set of cells `k ∈ {0, …, 2·3^{j+2}}^d` whose function `χ_{j,k}` is nonzero somewhere in `D`.
Such a cell lies in the layer `10·3^{-j}` of the boundary, so `#I_j ≤ C 3^{(d-1)j}`, and its cube of
side `3^{-j}` lies in `D`.
-/

public section

open MeasureTheory AnomalousScaling Homogenization Set Filter

namespace IntermittentField

variable {d : ℕ}

open scoped Classical in
/-- The cells of level `j` that meet the support of `φ_{j+1} - φ_j` inside `D`. -/
@[expose] noncomputable def ivselA_index (d j : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 * 3 ^ (j + 2) + 1)).filter fun k ↦
    ∃ x ∈ cube (0 : Vec d) 0, ivselA_chi j k x ≠ 0

private theorem ivselA_pow_cast (j : ℕ) : (3 : ℝ) ^ (j + 2) = 9 * 3 ^ j := by ring

private theorem ivselA_center_mul (j : ℕ) (k : Fin d → ℕ) (i : Fin d) :
    (3 : ℝ) ^ j * ivselA_center j k i = ((k i : ℝ) - 9 * 3 ^ j) / 9 := by
  unfold ivselA_center
  rw [ivselA_pow_cast]
  field_simp

/-- A cell of `I_j` has its cube of side `3^{-j}` inside `D`. -/
theorem ivselA_index_cube [NeZero d] {j : ℕ} {k : Fin d → ℕ} (hk : k ∈ ivselA_index d j) :
    cube (ivselA_center j k) (-((j : ℤ) + 1) + 1) ⊆ cube (0 : Vec d) 0 := by
  classical
  obtain ⟨x, hxD, hx⟩ := (Finset.mem_filter.1 hk).2
  have hx' := sofrac_mem_cube.1 hxD
  have h0 := (ivselA_chi_ne_zero_phi hx' hx).1
  intro y hy
  rw [Root.rootNear_mem_cube_iff] at hy
  rw [sofrac_mem_cube]
  intro i
  have hj : -((j : ℤ) + 1) + 1 = -(j : ℤ) := by ring
  rw [hj] at hy
  have hyi := hy i
  have hz := ivselA_zpow_mul j
  have ha : (0 : ℝ) < 3 ^ (j + 1) := by positivity
  have hb := ivselA_chi_ne_zero hx i
  have h6 := ivselA_phi_ne_zero h0 i
  have p1 := (abs_lt.1 hb)
  have p2 := abs_lt.1 hyi
  have p3 : (3 : ℝ) ^ (j + 1) * (3 ^ (-(j : ℤ)) / 2) = 3 / 2 := by
    rw [pow_succ]
    nlinarith
  have q1 := mul_lt_mul_of_pos_left p2.2 ha
  have q2 := mul_lt_mul_of_pos_left p2.1 ha
  rw [abs_lt]
  constructor
  · have : 0 < (3 : ℝ) ^ (j + 1) * (1 / 2 + y i) := by nlinarith [h6.2]
    nlinarith [(mul_pos_iff_of_pos_left ha).1 this]
  · have : 0 < (3 : ℝ) ^ (j + 1) * (1 / 2 - y i) := by nlinarith [h6.1]
    nlinarith [(mul_pos_iff_of_pos_left ha).1 this]

/-- The values of a coordinate `k_i` of a cell in the boundary layer, at level `j`. -/
private def ivselA_band (j : ℕ) : Finset ℕ :=
  Finset.Icc (27 * 3 ^ j / 2 - 91) (27 * 3 ^ j / 2 + 1) ∪ Finset.Icc (9 * 3 ^ j / 2) (9 * 3 ^ j / 2 + 91)

private theorem ivselA_band_card (j : ℕ) : (ivselA_band j).card ≤ 185 := by
  unfold ivselA_band
  refine (Finset.card_union_le _ _).trans ?_
  simp only [Nat.card_Icc]
  omega

/-- A cell of `I_j` has a coordinate in the boundary band. -/
private theorem ivselA_index_band [NeZero d] {j : ℕ} {k : Fin d → ℕ} (hk : k ∈ ivselA_index d j) :
    ∃ i, k i ∈ ivselA_band j := by
  classical
  obtain ⟨x, hxD, hx⟩ := (Finset.mem_filter.1 hk).2
  have hx' := sofrac_mem_cube.1 hxD
  have h1 := (ivselA_chi_ne_zero_phi hx' hx).2
  obtain ⟨i, hi⟩ := ivselA_phi_ne_one h1
  refine ⟨i, ?_⟩
  have hb := abs_lt.1 (ivselA_chi_ne_zero hx i)
  have hc := ivselA_center_mul j k i
  have ht : (0 : ℝ) < 3 ^ j := by positivity
  have hh := abs_lt.1 (hx' i)
  have e : (3 : ℝ) ^ (j + 1) * (x i - ivselA_center j k i) = 3 * ((3 : ℝ) ^ j * (x i) - 3 ^ j * ivselA_center j k i) := by
    ring
  rw [e, hc] at hb
  unfold ivselA_band
  rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
  rcases hi with hi | hi
  · left
    have n1 : (27 * 3 ^ j : ℝ) < 2 * k i + 182 := by nlinarith [hb.1, hb.2]
    have n2 : (2 * k i : ℝ) < 27 * 3 ^ j + 2 := by nlinarith [hb.1, hb.2]
    have n1' : 27 * 3 ^ j < 2 * k i + 182 := by exact_mod_cast n1
    have n2' : 2 * k i < 27 * 3 ^ j + 2 := by exact_mod_cast n2
    generalize 3 ^ j = t at *
    omega
  · right
    have n1 : (2 * k i : ℝ) < 9 * 3 ^ j + 182 := by nlinarith [hb.1, hb.2]
    have n2 : (9 * 3 ^ j : ℝ) < 2 * k i + 2 := by nlinarith [hb.1, hb.2]
    have n1' : 2 * k i < 9 * 3 ^ j + 182 := by exact_mod_cast n1
    have n2' : 9 * 3 ^ j < 2 * k i + 2 := by exact_mod_cast n2
    generalize 3 ^ j = t at *
    omega

/-- `#I_j ≤ C 3^{(d-1)j}`. -/
theorem ivselA_index_card [NeZero d] : ∃ C : ℕ, ∀ j : ℕ, (ivselA_index d j).card ≤ C * 3 ^ ((d - 1) * j) := by
  classical
  refine ⟨d * 185 * 19 ^ (d - 1), fun j ↦ ?_⟩
  have hsub : ivselA_index d j ⊆ Finset.univ.biUnion fun i : Fin d ↦
      Fintype.piFinset fun l ↦ if l = i then ivselA_band j else Finset.range (2 * 3 ^ (j + 2) + 1) := by
    intro k hk
    obtain ⟨i, hi⟩ := ivselA_index_band hk
    have hk' := (Finset.mem_filter.1 hk).1
    rw [Fintype.mem_piFinset] at hk'
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_univ _, Fintype.mem_piFinset.2 fun l ↦ ?_⟩
    by_cases h : l = i
    · subst h
      simpa using hi
    · simpa [h] using hk' l
  have hcard : ∀ i : Fin d, (Fintype.piFinset fun l ↦ if l = i then ivselA_band j
      else Finset.range (2 * 3 ^ (j + 2) + 1)).card ≤ 185 * (19 * 3 ^ j) ^ (d - 1) := by
    intro i
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [Finset.prod_congr rfl (g := fun _ ↦ 2 * 3 ^ (j + 2) + 1) (fun l hl ↦ by
      simp [Finset.ne_of_mem_erase hl])]
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp only [↓reduceIte]
    refine Nat.mul_le_mul (ivselA_band_card j) (Nat.pow_le_pow_left ?_ _)
    rw [pow_succ, pow_succ]
    have : 0 < 3 ^ j := by positivity
    generalize 3 ^ j = t at *
    omega
  calc (ivselA_index d j).card ≤ (Finset.univ.biUnion fun i : Fin d ↦
      Fintype.piFinset fun l ↦ if l = i then ivselA_band j else Finset.range (2 * 3 ^ (j + 2) + 1)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i : Fin d, 185 * (19 * 3 ^ j) ^ (d - 1) :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ hcard i)
    _ = d * 185 * 19 ^ (d - 1) * 3 ^ ((d - 1) * j) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_pow, ← pow_mul, mul_comm j]
        ring

/-- On `D`, `χ_{j,k} ≥ 0`. -/
theorem ivselA_chi_nonneg [NeZero d] {j : ℕ} {k : Fin d → ℕ} {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) :
    0 ≤ ivselA_chi j k x :=
  mul_nonneg (sub_nonneg.2 (ivselA_phi_mono (sofrac_mem_cube.1 hx) j))
    (Finset.prod_nonneg fun _ _ ↦ ivselA_psi_nonneg _)

/-- On `D`, the cells of level `j` add up to `φ_{j+1} - φ_j`. -/
theorem ivselA_index_sum [NeZero d] (j : ℕ) {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) :
    ∑ k ∈ ivselA_index d j, ivselA_chi j k x = ivselA_phi (j + 1) x - ivselA_phi j x := by
  classical
  have hx' := sofrac_mem_cube.1 hx
  unfold ivselA_index
  rw [Finset.sum_filter_of_ne (fun k _ hk ↦ ⟨x, hx, hk⟩)]
  unfold ivselA_chi
  have h1 : ∀ i : Fin d, ∑ m ∈ Finset.range (2 * 3 ^ (j + 2) + 1),
      ivselA_psi ((3 : ℝ) ^ (j + 1) * (x i - ((m : ℝ) - 3 ^ (j + 2)) / 3 ^ (j + 2))) = 1 := fun i ↦ by
    have hs : |(3 : ℝ) ^ (j + 1) * x i| ≤ ((3 ^ (j + 2) : ℕ) : ℝ) / 3 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      push_cast
      rw [pow_succ _ (j + 1)]
      nlinarith [(hx' i).le, pow_pos (by norm_num : (0 : ℝ) < 3) (j + 1)]
    have := ivselA_psi_sum (3 ^ (j + 2)) hs
    rw [← this]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    push_cast
    field_simp
    ring
  have h2 := Finset.prod_univ_sum (fun _ : Fin d ↦ Finset.range (2 * 3 ^ (j + 2) + 1))
    (fun i m ↦ ivselA_psi ((3 : ℝ) ^ (j + 1) * (x i - ((m : ℝ) - 3 ^ (j + 2)) / 3 ^ (j + 2))))
  simp only [h1, Finset.prod_const_one] at h2
  rw [← Finset.mul_sum]
  unfold ivselA_center
  rw [← h2, mul_one]

/-- On `D`, the cells of all levels add up to `1`. -/
theorem ivselA_index_hasSum [NeZero d] {x : Vec d} (hx : x ∈ cube (0 : Vec d) 0) :
    HasSum (fun j : ℕ ↦ ∑ k ∈ ivselA_index d j, ivselA_chi j k x) 1 := by
  have hx' := sofrac_mem_cube.1 hx
  simp_rw [ivselA_index_sum _ hx]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ sub_nonneg.2 (ivselA_phi_mono hx' j))]
  simp_rw [Finset.sum_range_sub (fun j ↦ ivselA_phi j x), ivselA_phi_zero hx', sub_zero]
  exact ivselA_phi_tendsto hx'

/-- (Step 3, 07:96) The partition of unity `χ_{j,z}`: the cells of level `j` are indexed by a set `I_j` of
size `≤ C 3^{(d-1)j}`; each `χ_{j,k}` is `C¹`, compactly supported in the cube `z + □_{-(j+1)}`, whose
enlargement `z + □_{-j}` lies in `D`; it has test size `≤ Cχ` at scale `3^{-(j+1)}`, is `≥ 0` on `D`, and
`∑_j ∑_{k ∈ I_j} χ_{j,k} = 1` on `D`. -/
theorem ivselA_partition (d : ℕ) [NeZero d] :
    ∃ (C : ℕ) (Cχ : ℝ), 0 ≤ Cχ ∧ (∀ j : ℕ, (ivselA_index d j).card ≤ C * 3 ^ ((d - 1) * j)) ∧
      (∀ (j : ℕ), ∀ k ∈ ivselA_index d j,
        cube (ivselA_center j k) (-((j : ℤ) + 1) + 1) ⊆ cube (0 : Vec d) 0 ∧
        ContDiff ℝ 1 (ivselA_chi j k) ∧ HasCompactSupport (ivselA_chi j k) ∧
        tsupport (ivselA_chi j k) ⊆ cube (ivselA_center j k) (-((j : ℤ) + 1)) ∧
        SpontaneousStochasticity.PairingScaling.pairingTestSize (-((j : ℤ) + 1)) (ivselA_chi j k) ≤
          ENNReal.ofReal Cχ) ∧
      (∀ x ∈ cube (0 : Vec d) 0, (∀ j k, 0 ≤ ivselA_chi j k x) ∧
        HasSum (fun j : ℕ ↦ ∑ k ∈ ivselA_index d j, ivselA_chi j k x) 1) := by
  obtain ⟨C, hC⟩ := ivselA_index_card (d := d)
  obtain ⟨Cχ, hCχ, hT⟩ := ivselA_chi_testSize d
  exact ⟨C, Cχ, hCχ, hC, fun j k hk ↦ ⟨ivselA_index_cube hk, ivselA_chi_contDiff j k,
    ivselA_chi_hasCompactSupport j k, ivselA_chi_tsupport j k, hT j k⟩,
    fun x hx ↦ ⟨fun j k ↦ ivselA_chi_nonneg hx, ivselA_index_hasSum hx⟩⟩

end IntermittentField
