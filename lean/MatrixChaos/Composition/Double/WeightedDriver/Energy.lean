module

public import MatrixChaos.Common.Euler.L2.Energy
import MatrixChaos.Common.Euler.L2.Refinement
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Tactic.Abel

/-! # Squared distance between products of independent centred steps -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos

open EulerL2

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem weightedStep_indep_prefix {N k : ℕ} (hk : k < N)
    {X Y : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hind : iIndepFun (fun (j : Fin N) ω => (X j ω, Y j ω)) P)
    (hm : ∀ j : Fin N, AEMeasurable (fun ω => (X j ω, Y j ω)) P) :
    IndepFun (fun ω => (X k ω, Y k ω))
      (fun ω => (((List.range k).reverse.map fun j => 1 + X j ω).prod,
                 ((List.range k).reverse.map fun j => 1 + Y j ω).prod)) P := by
  let S : Finset (Fin N) := {⟨k, hk⟩}
  let T : Finset (Fin N) := Finset.univ.filter fun j => (j : ℕ) < k
  have hd : Disjoint S T := by
    simp [S, T]
  let e (j : Fin k) : T := ⟨⟨j, j.isLt.trans hk⟩, by simp [T, j.isLt]⟩
  let F (z : T → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :=
    (((List.finRange k).reverse.map fun j => 1 + (z (e j)).1).prod,
     ((List.finRange k).reverse.map fun j => 1 + (z (e j)).2).prod)
  have hmM : MeasurableMul₂ (Matrix (Fin d) (Fin d) ℝ) :=
    ⟨Measurable.of_eval fun i => Measurable.of_eval fun j => by
      simp only [Matrix.mul_apply]
      refine Finset.measurable_sum _ fun l _ => Measurable.fun_mul ?_ ?_
      · exact (measurable_pi_apply l).comp
          ((show Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => A i) from
            measurable_pi_apply i).comp measurable_fst)
      · exact (measurable_pi_apply j).comp
          ((show Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => A l) from
            measurable_pi_apply l).comp measurable_snd)⟩
  have hmA : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
  have hF : Measurable F := by
    refine Measurable.prodMk ?_ ?_
    · simpa only [List.map_map, Function.comp_def] using
        (List.measurable_fun_prod ((List.finRange k).reverse.map
          fun j => fun z : T → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => 1 + (z (e j)).1) (by
            intro f hf
            obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
            exact ((measurable_pi_apply (e j)).fst).const_add _))
    · simpa only [List.map_map, Function.comp_def] using
        (List.measurable_fun_prod ((List.finRange k).reverse.map
          fun j => fun z : T → Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => 1 + (z (e j)).2) (by
            intro f hf
            obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
            exact ((measurable_pi_apply (e j)).snd).const_add _))
  have h := (hind.indepFun_finset₀ S T hd hm).comp
    (measurable_pi_apply (⟨⟨k, hk⟩, Finset.mem_singleton_self _⟩ : S)) hF
  have hr : (List.finRange k).map Fin.val = List.range k := by
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      simp
  have hrev : (List.finRange k).reverse.map Fin.val = (List.range k).reverse := by
    rw [List.map_reverse, hr]
  convert h using 1
  · rfl
  · funext ω
    simp only [Function.comp_apply, F, e, ← hrev, List.map_map]
    rfl

/-- For products with the latest step on the left, the squared product distance is bounded
by the accumulated squared step distances. -/
theorem energy_prod_sub_prod_le [IsProbabilityMeasure P] {N : ℕ}
    {X Y : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hind : iIndepFun (fun (k : Fin N) ω => (X k ω, Y k ω)) P)
    (hX : ∀ k < N, ∀ i j, MemLp (fun ω => X k ω i j) 2 P)
    (hY : ∀ k < N, ∀ i j, MemLp (fun ω => Y k ω i j) 2 P)
    (hXc : ∀ k < N, ∀ i j, ∫ ω, X k ω i j ∂P = 0)
    (hYc : ∀ k < N, ∀ i j, ∫ ω, Y k ω i j ∂P = 0)
    {a e : ℕ → ℝ} (hXa : ∀ k < N, EulerL2.energy P (X k) ≤ a k)
    (hYa : ∀ k < N, EulerL2.energy P (Y k) ≤ a k)
    (he : ∀ k < N, EulerL2.energy P (fun ω => X k ω - Y k ω) ≤ e k) :
    EulerL2.energy P (fun ω => ((List.range N).reverse.map fun k => 1 + X k ω).prod -
        ((List.range N).reverse.map fun k => 1 + Y k ω).prod) ≤
      2 * d * Real.exp (3 * ∑ k ∈ Finset.range N, a k) * ∑ k ∈ Finset.range N, e k := by
  let A (k : ℕ) (ω : Ω) := ((List.range k).reverse.map fun j => 1 + X j ω).prod
  let B (k : ℕ) (ω : Ω) := ((List.range k).reverse.map fun j => 1 + Y j ω).prod
  let D k (ω : Ω) := A k ω - B k ω
  let I k := ∑ j ∈ Finset.range k, a j
  let E k := ∑ j ∈ Finset.range k, e j
  have hm (j : Fin N) : AEMeasurable (fun ω => (X j ω, Y j ω)) P :=
    (AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun l => (hX j j.isLt i l).aemeasurable).prodMk
      (AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun l => (hY j j.isLt i l).aemeasurable)
  have hB (k : ℕ) (ω : Ω) : B (k + 1) ω = B k ω + Y k ω * B k ω := by
    simp only [B, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, add_mul, one_mul]
  have hD (k : ℕ) (ω : Ω) : D (k + 1) ω = D k ω +
      (X k ω * D k ω + (X k ω - Y k ω) * B k ω) := by
    simp only [D, A, B, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, add_mul, one_mul, mul_sub, sub_mul]
    abel
  have ha k (hk : k < N) : 0 ≤ a k := (energy_nonneg _).trans (hXa k hk)
  have he0 k (hk : k < N) : 0 ≤ e k := (energy_nonneg _).trans (he k hk)
  have hresult : ∀ k ≤ N,
      (∀ i j, MemLp (fun ω => B k ω i j) 2 P) ∧ (∀ i j, MemLp (fun ω => D k ω i j) 2 P) ∧
      energy P (B k) ≤ d * Real.exp (I k) ∧
      energy P (D k) ≤ 2 * d * Real.exp (3 * I k) * E k := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨fun i j => memLp_const _, fun i j => ?_, ?_, ?_⟩
        · simp [D, A, B]
        · simp [B, I, energy, frobNorm_one_eq, Real.sq_sqrt]
        · simp [D, A, B, E, energy, frobNorm, frob]
    | succ k ih =>
        have hk' : k < N := hk
        obtain ⟨hb, hd, hbE, hdE⟩ := ih (Nat.le_of_lt hk')
        have h := weightedStep_indep_prefix hk' hind hm
        have hsub : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
          inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
        have hmap : Measurable (fun z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
            (z.1 - z.2, z.2)) := (measurable_fst.sub measurable_snd).prodMk measurable_snd
        have hx := h.comp measurable_fst hmap
        have hy := h.comp measurable_snd (measurable_snd.prodMk measurable_snd)
        have hxy := h.comp (measurable_fst.sub measurable_snd) hmap
        change IndepFun (X k) (fun ω => (D k ω, B k ω)) P at hx
        change IndepFun (Y k) (fun ω => (B k ω, B k ω)) P at hy
        change IndepFun (fun ω => X k ω - Y k ω) (fun ω => (D k ω, B k ω)) P at hxy
        have hl i j : MemLp (fun ω => (X k ω - Y k ω) i j) 2 P :=
          (hX k hk' i j).sub (hY k hk' i j)
        have hc i j : ∫ ω, (X k ω - Y k ω) i j ∂P = 0 := by
          simp only [Matrix.sub_apply]
          rw [integral_sub ((hX k hk' i j).integrable (by norm_num))
            ((hY k hk' i j).integrable (by norm_num)), hXc k hk', hYc k hk', sub_zero]
        have hyl := memLp_indep_mul (hy.comp measurable_id measurable_snd) (hY k hk') hb
        have hxl := memLp_indep_mul (hx.comp measurable_id measurable_fst) (hX k hk') hd
        have hxyl := memLp_indep_mul (hxy.comp measurable_id measurable_snd) hl hb
        have ha' := ha k hk'
        have hI : 0 ≤ I k := Finset.sum_nonneg fun j hj => ha j ((Finset.mem_range.mp hj).trans hk')
        have hE : 0 ≤ E k := Finset.sum_nonneg fun j hj => he0 j ((Finset.mem_range.mp hj).trans hk')
        have hI' : I (k + 1) = I k + a k := Finset.sum_range_succ ..
        have hE' : E (k + 1) = E k + e k := Finset.sum_range_succ ..
        refine ⟨fun i j => ?_, fun i j => ?_, ?_, ?_⟩
        · rw [funext fun ω => congrArg (fun M => M i j) (hB k ω)]
          exact (hb i j).add (hyl i j)
        · rw [funext fun ω => congrArg (fun M => M i j) (hD k ω)]
          exact (hd i j).add ((hxl i j).add (hxyl i j))
        · rw [funext (hB k), hI']
          calc
            _ ≤ energy P (B k) + energy P (Y k) * energy P (B k) :=
              energy_add_indep_mul_le hy (hY k hk') hb hb (hYc k hk')
            _ = (1 + energy P (Y k)) * energy P (B k) := by ring
            _ ≤ (1 + a k) * (d * Real.exp (I k)) :=
              mul_le_mul (add_le_add_right (hYa k hk') _) hbE (energy_nonneg _) (by positivity)
            _ ≤ Real.exp (a k) * (d * Real.exp (I k)) :=
              mul_le_mul_of_nonneg_right (by rw [add_comm]; exact Real.add_one_le_exp _) (by positivity)
            _ = _ := by rw [Real.exp_add]; ring
        · rw [funext (hD k), hI', hE']
          have hg : 1 + 2 * a k ≤ Real.exp (3 * a k) :=
            (by linarith only [ha'] : 1 + 2 * a k ≤ 3 * a k + 1).trans (Real.add_one_le_exp _)
          have hmono : Real.exp (I k) ≤ Real.exp (3 * (I k + a k)) :=
            Real.exp_le_exp.mpr (by linarith only [ha', hI])
          calc
            _ ≤ (1 + 2 * energy P (X k)) * energy P (D k) +
                2 * energy P (fun ω => X k ω - Y k ω) * energy P (B k) :=
              energy_two_updates_le hx hxy (hX k hk') hl hd hb (hXc k hk') hc
            _ ≤ (1 + 2 * a k) * (2 * d * Real.exp (3 * I k) * E k) +
                2 * e k * (d * Real.exp (I k)) := by
              exact add_le_add
                (mul_le_mul (by linarith only [hXa k hk']) hdE (energy_nonneg _) (by positivity))
                (mul_le_mul (by linarith only [he k hk']) hbE (energy_nonneg _) (mul_nonneg (by norm_num) (he0 k hk')))
            _ ≤ Real.exp (3 * a k) * (2 * d * Real.exp (3 * I k) * E k) +
                2 * e k * (d * Real.exp (3 * (I k + a k))) :=
              add_le_add (mul_le_mul_of_nonneg_right hg (by positivity))
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by positivity))
                  (mul_nonneg (by norm_num) (he0 k hk')))
            _ = _ := by
              rw [show 3 * (I k + a k) = 3 * I k + 3 * a k by ring, Real.exp_add]
              ring
  exact (hresult N le_rfl).2.2.2

end MatrixChaos
