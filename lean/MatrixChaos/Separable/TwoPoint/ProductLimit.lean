module

public import MatrixChaos.Common.Euler.Moments.Limit
public import MatrixChaos.Frozen.Defs.kernelK
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Scalar Euler products along increments of the integrated spatial kernel. These increments
can have either sign, so the error estimate uses their total absolute variation. -/

public section

open Filter Topology
open scoped NNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {x y : EuclideanSpace ℝ (Fin d)}

private theorem abs_log_one_add_sub_le {u m : ℝ} (hu : |u| ≤ m) (hm : m ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * m * |u| := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg]; linarith) 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one, sub_neg_eq_add,
    abs_neg, one_add_one_eq_two] at h
  rw [show -u + Real.log (1 + u) = Real.log (1 + u) - u by ring] at h
  refine h.trans ?_
  have hd : 0 < 1 - |u| := by linarith
  calc
    |u| ^ 2 / (1 - |u|) ≤ 2 * |u| ^ 2 := by
      rw [div_le_iff₀ hd]
      have h' := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - |u|) by linarith)
        (sq_nonneg |u|)
      nlinarith only [h']
    _ ≤ 2 * m * |u| := by
      simpa only [pow_two, mul_assoc] using
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (abs_nonneg u)) (by norm_num : 0 ≤ (2 : ℝ))

private theorem scalar_prod_bounds (m : ℝ) (hm : m ≤ 1 / 2) (u : List ℝ)
    (hu : ∀ a ∈ u, |a| ≤ m) :
    Real.exp (u.sum - 2 * m * (u.map abs).sum) ≤ (u.map (1 + ·)).prod ∧
      (u.map (1 + ·)).prod ≤ Real.exp (u.sum + 2 * m * (u.map abs).sum) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    obtain ⟨hl, hh⟩ := ih fun b hb => hu b (List.mem_cons_of_mem _ hb)
    have ha := hu a (List.mem_cons_self ..)
    have hp : 0 < 1 + a := by linarith [(abs_le.1 ha).1]
    have hlog := abs_le.1 (abs_log_one_add_sub_le ha hm)
    have hlo : Real.exp (a - 2 * m * |a|) ≤ 1 + a := by
      rw [← Real.exp_log hp, Real.exp_le_exp]
      linarith only [hlog.1]
    have hhi : 1 + a ≤ Real.exp (a + 2 * m * |a|) := by
      rw [← Real.exp_log hp, Real.exp_le_exp]
      linarith only [hlog.2]
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    constructor
    · rw [mul_add, add_sub_add_comm, Real.exp_add]
      exact mul_le_mul hlo hl (Real.exp_pos _).le hp.le
    · rw [mul_add, add_add_add_comm, Real.exp_add]
      exact mul_le_mul hhi hh ((Real.exp_pos _).le.trans hl) (Real.exp_pos _).le

private theorem sum_kernel_steps (k : ℝ) {t : ℝ≥0} {π : List ℝ≥0} (hπ : IsPartition t π) :
    ((π.zip π.tail).map fun p => k * (kernelK k₀ p.2 x y - kernelK k₀ p.1 x y)).sum =
      k * kernelK k₀ t x y := by
  refine IsPartition.induction (motive := fun t π =>
    ((π.zip π.tail).map fun p => k * (kernelK k₀ p.2 x y - kernelK k₀ p.1 x y)).sum =
      k * kernelK k₀ t x y) (by simp [kernelK]) (fun a b π hπ _ ih => ?_) hπ
  obtain ⟨r, rfl⟩ := List.getLast?_eq_some_iff.1 hπ.2.1
  rw [List.append_assoc, List.singleton_append, partition_zip_tail_append_cons r [b] a,
    List.map_append, List.sum_append, ih]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  ring

private theorem ordered_pair {π : List ℝ≥0} (hs : π.Pairwise (· < ·)) {p : ℝ≥0 × ℝ≥0}
    (hp : p ∈ π.zip π.tail) : p.1 ≤ p.2 := by
  induction π with
  | nil => simp at hp
  | cons a π ih =>
    cases π with
    | nil => simp at hp
    | cons b π =>
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ((List.pairwise_cons.1 hs).1 b (by simp)).le
      · exact ih (List.pairwise_cons.1 hs).2 hp

/-- Scalar factors obtained by applying the moment recursion to one eigenspace. -/
theorem tendsto_prod_kernel_steps {ι : Type*} {l : Filter ι} {t : ℝ≥0}
    (hk₀ : SatisfiesK1 k₀) (k : ℝ) {π : ι → List ℝ≥0}
    (hπ : ∀ᶠ n in l, IsPartition t (π n))
    (hmesh : Tendsto (fun n => (mesh (π n) : ℝ)) l (𝓝 0)) :
    Tendsto (fun n => (((π n).zip (π n).tail).map
      fun p => 1 + k * (kernelK k₀ p.2 x y - kernelK k₀ p.1 x y)).prod) l
      (𝓝 (Real.exp (k * kernelK k₀ t x y))) := by
  obtain ⟨C, hC⟩ := hk₀.2.1
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  let A := |k| * C
  have hA : 0 ≤ A := mul_nonneg (abs_nonneg _) hC₀
  let f := fun s : ℝ => k₀ (Real.exp s • (x - y))
  have hf : Continuous f := hk₀.1.comp (Real.continuous_exp.smul continuous_const)
  let step := fun p : ℝ≥0 × ℝ≥0 => k * (kernelK k₀ p.2 x y - kernelK k₀ p.1 x y)
  have hstep (p : ℝ≥0 × ℝ≥0) (hp : p.1 ≤ p.2) : |step p| ≤ A * ((p.2 : ℝ) - p.1) := by
    have e : kernelK k₀ p.2 x y - kernelK k₀ p.1 x y = ∫ s in (p.1 : ℝ)..p.2, f s := by
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 (p.1 : ℝ))
        (hf.intervalIntegrable (μ := MeasureTheory.volume) (p.1 : ℝ) (p.2 : ℝ))
      exact sub_eq_of_eq_add' h.symm
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := (p.1 : ℝ)) (b := (p.2 : ℝ))
      (fun s _ => by simpa only [Real.norm_eq_abs] using hC (Real.exp s • (x - y)))
    rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.2 hp)), Real.norm_eq_abs] at hb
    simp only [step, e, abs_mul, A, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  let m := fun n => A * (mesh (π n) : ℝ)
  have hm : Tendsto m l (𝓝 0) := by simpa only [mul_zero] using hmesh.const_mul A
  have hsmall := hm.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  have he : Tendsto (fun n => 2 * m n * (A * t)) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hm.const_mul 2).mul_const (A * (t : ℝ))
  have hl := (he.const_sub (k * kernelK k₀ t x y)).rexp
  have hr := (he.const_add (k * kernelK k₀ t x y)).rexp
  have hbounds : ∀ᶠ n in l,
      Real.exp (k * kernelK k₀ t x y - 2 * m n * (A * t)) ≤
        (((π n).zip (π n).tail).map fun p => 1 + step p).prod ∧
      (((π n).zip (π n).tail).map fun p => 1 + step p).prod ≤
        Real.exp (k * kernelK k₀ t x y + 2 * m n * (A * t)) := by
    filter_upwards [hπ, hsmall] with n hn hmn
    let ps := (π n).zip (π n).tail
    have hn' (p : ℝ≥0 × ℝ≥0) (hp : p ∈ ps) := ordered_pair hn.2.2 hp
    have hsize : ∀ a ∈ ps.map step, |a| ≤ m n := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      refine (hstep p (hn' p hp)).trans (mul_le_mul_of_nonneg_left ?_ hA)
      rw [← NNReal.coe_sub (hn' p hp)]
      exact NNReal.coe_le_coe.2 (sub_le_mesh hp)
    have hv : (ps.map (fun p => |step p|)).sum ≤ A * t := by
      rw [← hn.sum_steps, ← List.sum_map_mul_left]
      change (ps.map (fun p => |step p|)).sum ≤ (ps.map _).sum
      exact List.sum_le_sum (fun p hp => hstep p (hn' p hp))
    obtain ⟨hlo, hhi⟩ := scalar_prod_bounds (m n) hmn (ps.map step) hsize
    rw [List.map_map, List.map_map, sum_kernel_steps k hn] at hlo hhi
    have he' := mul_le_mul_of_nonneg_left hv (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ))
      (mul_nonneg hA (NNReal.coe_nonneg (mesh (π n)))))
    exact ⟨(Real.exp_le_exp.2 (sub_le_sub_left he' _)).trans hlo,
      hhi.trans (Real.exp_le_exp.2 (add_le_add_right he' _))⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hl) (by simpa only [add_zero] using hr)
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

end MatrixChaos.Separable
