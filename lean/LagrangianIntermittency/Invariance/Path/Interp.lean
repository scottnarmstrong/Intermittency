module

public import AnomalousScaling.Model.Core.Rotation
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc

/-! # The piecewise affine interpolation of Proposition `p.clt`, Step 6

`sections/10-clt.tex:102-106`. For `v ∈ (ℝ^d)^N` and the mesh `t_i = i s₊/N`, `llclt3_curve s₊ v` is
the path which takes the value `∑_{l<i} v_l` at `t_i` and is affine in between; it is `Π φ − φ(0)`
when `v_i = φ(t_{i+1}) − φ(t_i)`. -/

public section

open Homogenization

namespace LagrangianIntermittency.Invariance

variable {d N : ℕ}

/-- The node `t_i = i s₊/N` of the mesh of `[0, s₊]`. -/
noncomputable def llclt3_node {sp : ℝ} (hsp : 0 ≤ sp) (N i : ℕ) : Set.Icc (0 : ℝ) sp :=
  Set.projIcc 0 sp hsp ((i : ℝ) * (sp / N))

/-- The node is `i s₊/N` for `i ≤ N`. -/
theorem llclt3_node_val {sp : ℝ} (hsp : 0 ≤ sp) {N i : ℕ} (hi : i ≤ N) :
    (llclt3_node hsp N i : ℝ) = (i : ℝ) * (sp / N) := by
  have h0 : 0 ≤ (i : ℝ) * (sp / N) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg hsp (Nat.cast_nonneg _))
  have h1 : (i : ℝ) * (sp / N) ≤ sp := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · simpa [hN] using hsp
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    calc (i : ℝ) * (sp / N) ≤ N * (sp / N) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (div_nonneg hsp hN'.le)
      _ = sp := mul_div_cancel₀ _ hN'.ne'
  rw [llclt3_node, Set.projIcc_of_mem hsp ⟨h0, h1⟩]

/-- The piecewise affine path with increments `v` on the mesh of `[0, s₊]` with `N` steps. -/
noncomputable def llclt3_curve (sp : ℝ) (v : Fin N → Vec d) : C(Set.Icc (0 : ℝ) sp, Vec d) :=
  ⟨fun s ↦ ∑ i : Fin N, max 0 (min 1 (((s : ℝ) - (i : ℕ) * (sp / N)) / (sp / N))) • v i, by
    fun_prop⟩

/-- The interpolation depends continuously on the increments, for the uniform norm. -/
theorem llclt3_continuous_curve (sp : ℝ) :
    Continuous fun v : Fin N → Vec d ↦ llclt3_curve sp v := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun p : (Fin N → Vec d) × Set.Icc (0 : ℝ) sp ↦
    ∑ i : Fin N, max 0 (min 1 (((p.2 : ℝ) - (i : ℕ) * (sp / N)) / (sp / N))) • p.1 i
  fun_prop

/-- The interpolation is `1`-Lipschitz in each increment. -/
theorem llclt3_curve_update (sp : ℝ) (v : Fin N → Vec d) (j : Fin N) (u u' : Vec d)
    (s : Set.Icc (0 : ℝ) sp) :
    Book.Ch02.vecNorm (llclt3_curve sp (Function.update v j u) s -
      llclt3_curve sp (Function.update v j u') s) ≤ Book.Ch02.vecNorm (u - u') := by
  set c : ℝ := max 0 (min 1 (((s : ℝ) - (j : ℕ) * (sp / N)) / (sp / N))) with hc
  have h : llclt3_curve sp (Function.update v j u) s - llclt3_curve sp (Function.update v j u') s =
      c • (u - u') := by
    simp only [llclt3_curve, ContinuousMap.coe_mk, ← Finset.sum_sub_distrib, ← smul_sub]
    rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [Function.update_of_ne hi]) (by simp)]
    simp [hc]
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rw [h, Book.Ch02.vecNorm, Book.Ch02.vecNorm, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg hc0]
  exact mul_le_of_le_one_left (norm_nonneg _) hc1

/-- The value of the interpolation of the increments of `V` on the `j`-th step of the mesh. -/
private theorem llclt3_curve_step {sp : ℝ} (hsp : 0 < sp) (hN : 0 < N) (V : ℕ → Vec d) {j : ℕ}
    (hj : j < N) (s : Set.Icc (0 : ℝ) sp) (h1 : (j : ℝ) * (sp / N) ≤ s)
    (h2 : (s : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (sp / N)) :
    llclt3_curve sp (fun i : Fin N ↦ V (i + 1) - V i) s =
      V j - V 0 + (((s : ℝ) - j * (sp / N)) / (sp / N)) • (V (j + 1) - V j) := by
  have hδ : 0 < sp / N := div_pos hsp (by exact_mod_cast hN)
  set δ := sp / N with hδdef
  set c : ℕ → ℝ := fun i ↦ max 0 (min 1 (((s : ℝ) - i * δ) / δ)) with hc
  have hlt (i : ℕ) (hi : i < j) : c i = 1 := by
    have h : 1 ≤ ((s : ℝ) - i * δ) / δ := by
      rw [le_div_iff₀ hδ]
      have : ((i : ℝ) + 1) * δ ≤ j * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδ.le
      linarith
    simp only [hc, min_eq_left h, max_eq_right zero_le_one]
  have hgt (i : ℕ) (hi : j < i) : c i = 0 := by
    have h : ((s : ℝ) - i * δ) / δ ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ hδ.le
      have : ((j + 1 : ℕ) : ℝ) * δ ≤ i * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδ.le
      linarith
    exact max_eq_left ((min_le_right _ _).trans h)
  have hjj : c j = ((s : ℝ) - j * δ) / δ := by
    have h0 : 0 ≤ ((s : ℝ) - j * δ) / δ := div_nonneg (by linarith) hδ.le
    have h1' : ((s : ℝ) - j * δ) / δ ≤ 1 := by
      rw [div_le_one hδ]
      push_cast at h2
      linarith
    simp only [hc, min_eq_right h1', max_eq_right h0]
  change ∑ i : Fin N, c i • (V (i + 1) - V i) = _
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ c i • (V (i + 1) - V i)),
    ← Finset.sum_subset (Finset.range_subset_range.2 (Nat.succ_le_of_lt hj)) fun i _ hi ↦ by
      rw [hgt i (by simpa [Nat.lt_succ_iff] using hi), zero_smul],
    Finset.sum_range_succ, hjj]
  congr 1
  rw [← Finset.sum_range_sub V j]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hlt i (Finset.mem_range.1 hi), one_smul]

/-- `‖φ − Π φ‖ ≤ 2ϖ(φ)` (`10:102`): if `φ(0) = 0` and `φ` stays within `B` of `φ(t_j)` on every
step `[t_j, t_{j+1}]`, then `φ` is within `2B` of the interpolation of its increments. -/
theorem llclt3_vecNorm_sub_curve_le {sp : ℝ} (hsp : 0 < sp) (hN : 0 < N)
    (φ : C(Set.Icc (0 : ℝ) sp, Vec d)) (h0 : φ (llclt3_node hsp.le N 0) = 0) {B : ℝ}
    (hB : ∀ j < N, ∀ s : Set.Icc (0 : ℝ) sp, (j : ℝ) * (sp / N) ≤ s →
      (s : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (sp / N) →
      Book.Ch02.vecNorm (φ s - φ (llclt3_node hsp.le N j)) ≤ B) (s : Set.Icc (0 : ℝ) sp) :
    Book.Ch02.vecNorm (φ s - llclt3_curve sp (fun i : Fin N ↦
      φ (llclt3_node hsp.le N (i + 1)) - φ (llclt3_node hsp.le N i)) s) ≤ 2 * B := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 < sp / N := div_pos hsp hN'
  set δ := sp / N with hδdef
  set j : ℕ := min ⌊(s : ℝ) / δ⌋₊ (N - 1) with hjdef
  have hj : j < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN one_pos)
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have h1 : (j : ℝ) * δ ≤ s := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (min_le_left _ _)) hδ.le).trans ?_
    exact (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg hs0 hδ.le))
  have h2 : (s : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * δ := by
    rcases le_total ⌊(s : ℝ) / δ⌋₊ (N - 1) with h | h
    · rw [hjdef, min_eq_left h]
      push_cast
      exact ((div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)).le
    · rw [hjdef, min_eq_right h, Nat.sub_add_cancel hN]
      exact s.2.2.trans_eq (mul_div_cancel₀ _ hN'.ne').symm
  have hnext : (llclt3_node hsp.le N (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * δ :=
    llclt3_node_val hsp.le (Nat.succ_le_of_lt hj)
  have hB1 := hB j hj s h1 h2
  have hB2 := hB j hj (llclt3_node hsp.le N (j + 1))
    (hnext ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hδ.le) hnext.le
  rw [llclt3_curve_step hsp hN (fun i ↦ φ (llclt3_node hsp.le N i)) hj s h1 h2, h0, sub_zero,
    ← sub_sub]
  set θ : ℝ := ((s : ℝ) - j * (sp / N)) / (sp / N) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.2 h1) hδ.le
  have hθ1 : θ ≤ 1 := by
    rw [hθ, ← hδdef, div_le_one hδ]
    push_cast at h2
    linarith
  unfold Book.Ch02.vecNorm at hB1 hB2 ⊢
  rw [WithLp.toLp_sub, WithLp.toLp_smul, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add hB1 ?_)
  rw [norm_smul, Real.norm_of_nonneg hθ0]
  exact (mul_le_of_le_one_left (norm_nonneg _) hθ1).trans hB2

end LagrangianIntermittency.Invariance
