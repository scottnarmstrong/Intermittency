module

public import IntermittentField.Second.Spectrum.Struct

import IntermittentField.Second.Spectrum.Positive

/-!
# The trace of `K̂` (`sections/10-second.tex:98-99`): `f_* ≤ tr K̂`
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Metric Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

/-- `tr K̂(p) = Σ_{a,b} K̂_{ab,ab}(p)`. -/
@[expose] noncomputable def sospecTr (μ₀ : Measure (ShellField d)) (p : Vec d) : ℝ :=
  ∑ a, ∑ b, sospecKhat μ₀ a b a b p

omit hlaw in
theorem sospec_Khat_diag_nonneg (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
    (hs : PointRangeDependence M) (a b : Fin d) (p : Vec d) : 0 ≤ sospecKhat μ₀ a b a b p := by
  have h := sospec_fourier_nonneg hlaw hs (Matrix.of fun x y ↦ if x = a ∧ y = b then (1 : ℝ) else 0) p
  rw [Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx]) (by simp),
    Finset.sum_eq_single b (fun x _ hx ↦ by simp [hx]) (by simp),
    Finset.sum_eq_single a (fun x _ hx ↦ by simp [hx]) (by simp),
    Finset.sum_eq_single b (fun x _ hx ↦ by simp [hx]) (by simp)] at h
  simpa using h


theorem sospec_Tr_rot (hs : PointRangeDependence M) (hR : IsRotationInvariant M) {R : Mat d}
    (hRo : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (p : Vec d) :
    sospecTr μ₀ p = sospecTr μ₀ ((matTranspose R).mulVec p) := by
  have hRR : ∀ i j, ∑ l, R l i * R l j = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).1 hRo) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  unfold sospecTr
  simp only [sospec_Khat_rot hlaw hs hR hRo _ _ _ _ p]
  have hmove : ∀ T : Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → ℝ,
      ∑ a, ∑ b, ∑ a', ∑ b', ∑ l', ∑ c', T a b a' b' l' c' =
        ∑ a', ∑ b', ∑ l', ∑ c', ∑ a, ∑ b, T a b a' b' l' c' := by
    intro T
    calc ∑ a, ∑ b, ∑ a', ∑ b', ∑ l', ∑ c', T a b a' b' l' c'
        = ∑ a, ∑ a', ∑ b, ∑ b', ∑ l', ∑ c', T a b a' b' l' c' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a', ∑ a, ∑ b, ∑ b', ∑ l', ∑ c', T a b a' b' l' c' := Finset.sum_comm
      _ = ∑ a', ∑ a, ∑ b', ∑ b, ∑ l', ∑ c', T a b a' b' l' c' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a', ∑ b', ∑ a, ∑ b, ∑ l', ∑ c', T a b a' b' l' c' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a', ∑ b', ∑ a, ∑ l', ∑ b, ∑ c', T a b a' b' l' c' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a', ∑ b', ∑ l', ∑ a, ∑ b, ∑ c', T a b a' b' l' c' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a', ∑ b', ∑ l', ∑ a, ∑ c', ∑ b, T a b a' b' l' c' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hmove]
  refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  have hfac : ∀ l' c', ∑ a, ∑ b, R a a' * R b b' * R a l' * R b c' *
      sospecKhat μ₀ a' b' l' c' ((matTranspose R).mulVec p) =
      (if a' = l' then 1 else 0) * (if b' = c' then 1 else 0) *
        sospecKhat μ₀ a' b' l' c' ((matTranspose R).mulVec p) := by
    intro l' c'
    rw [← hRR a' l', ← hRR b' c', Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  simp only [hfac]
  rw [Finset.sum_eq_single a' (fun l' _ hl' ↦ by simp [Ne.symm hl']) (by simp)]
  rw [Finset.sum_eq_single b' (fun c' _ hc' ↦ by simp [Ne.symm hc']) (by simp)]
  simp


theorem sospec_F_nonneg (hs : PointRangeDependence M) (hd : 2 ≤ d) (t : ℝ) :
    0 ≤ sospecF μ₀ hd t :=
  sospec_Khat_diag_nonneg hlaw hs _ _ _

/-- `f_*(|p|) ≤ tr K̂(p)` (`sections/10-second.tex:98`). -/
theorem sospec_F_le_Tr (hs : PointRangeDependence M) (hR : IsRotationInvariant M) (hd : 2 ≤ d)
    (p : Vec d) (hp : p ≠ 0) : sospecF μ₀ hd (Book.Ch02.vecNorm p) ≤ sospecTr μ₀ p := by
  obtain ⟨R, hRo, hq, -⟩ := sospec_exists_axis_rot (⟨0, by omega⟩ : Fin d) p hp
  rw [sospec_Tr_rot hlaw hs hR hRo p, hq]
  unfold sospecTr sospecF
  refine (Finset.single_le_sum (f := fun b ↦ sospecKhat μ₀ ⟨0, by omega⟩ b ⟨0, by omega⟩ b _)
    (fun b _ ↦ sospec_Khat_diag_nonneg hlaw hs _ _ _) (Finset.mem_univ (⟨1, by omega⟩ : Fin d))).trans ?_
  exact Finset.single_le_sum (f := fun a ↦ ∑ b, sospecKhat μ₀ a b a b _)
    (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sospec_Khat_diag_nonneg hlaw hs _ _ _)
    (Finset.mem_univ (⟨0, by omega⟩ : Fin d))

end IntermittentField
