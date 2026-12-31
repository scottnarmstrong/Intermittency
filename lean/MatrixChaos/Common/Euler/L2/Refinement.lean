module

public import MatrixChaos.Common.Euler.L2.Block
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # Squared (L^2) error under partition refinement -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.EulerL2

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Λ : ℝ≥0} {C₀ : ℝ} {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The two centred updates in the product-difference recursion give an additive energy bound. -/
theorem energy_two_updates_le [IsProbabilityMeasure P]
    {U K D Q : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hU : IndepFun U (fun ω => (D ω, Q ω)) P)
    (hK : IndepFun K (fun ω => (D ω, Q ω)) P)
    (hUl : ∀ i j, MemLp (fun ω => U ω i j) 2 P)
    (hKl : ∀ i j, MemLp (fun ω => K ω i j) 2 P)
    (hDl : ∀ i j, MemLp (fun ω => D ω i j) 2 P)
    (hQl : ∀ i j, MemLp (fun ω => Q ω i j) 2 P)
    (hUm : ∀ i j, ∫ ω, U ω i j ∂P = 0)
    (hKm : ∀ i j, ∫ ω, K ω i j ∂P = 0) :
    energy P (fun ω => D ω + (U ω * D ω + K ω * Q ω)) ≤
      (1 + 2 * energy P U) * energy P D + 2 * energy P K * energy P Q := by
  have hUD : IndepFun U D P := hU.comp measurable_id measurable_fst
  have hKQ : IndepFun K Q P := hK.comp measurable_id measurable_snd
  have hUDl := memLp_indep_mul hUD hUl hDl
  have hKQl := memLp_indep_mul hKQ hKl hQl
  have hsum i j : MemLp (fun ω => (U ω * D ω + K ω * Q ω) i j) 2 P :=
    (hUDl i j).add (hKQl i j)
  have hcU := integral_entry_cross_indep_mul_eq_zero
    (show IndepFun U (fun ω => (D ω, D ω)) P from
      hU.comp measurable_id (measurable_fst.prodMk measurable_fst)) hUl hDl hDl hUm
  have hcK := integral_entry_cross_indep_mul_eq_zero hK hKl hDl hQl hKm
  have hc i j : ∫ ω, D ω i j * (U ω * D ω + K ω * Q ω) i j ∂P = 0 := by
    simp only [Matrix.add_apply, mul_add]
    have h₁ : Integrable (fun ω => D ω i j * (U ω * D ω) i j) P :=
      (hDl i j).integrable_mul (hUDl i j)
    have h₂ : Integrable (fun ω => D ω i j * (K ω * Q ω) i j) P :=
      (hDl i j).integrable_mul (hKQl i j)
    rw [integral_add h₁ h₂, hcU, hcK, add_zero]
  rw [energy_add_of_orthogonal hDl hsum hc]
  have hprod := add_le_add (energy_indep_mul_le hUD hUl hDl) (energy_indep_mul_le hKQ hKl hQl)
  nlinarith only [energy_add_le hUDl hKQl, hprod]

/-- A discrete accumulation bound for errors of order `δ * m` on a step of length `δ`. -/
theorem advance_error {k A m s t e e' : ℝ}
    (hk : 0 ≤ k) (hA : 0 ≤ A) (hm : 0 ≤ m) (hs : 0 ≤ s) (hst : s ≤ t)
    (he : e ≤ A * m * s * Real.exp (k * s))
    (hstep : e' ≤ (1 + k * (t - s)) * e + A * (t - s) * m) :
    e' ≤ A * m * t * Real.exp (k * t) := by
  have hδ := sub_nonneg.2 hst
  have hgrow : (1 + k * (t - s)) * Real.exp (k * s) ≤ Real.exp (k * t) := by
    rw [show k * t = k * (t - s) + k * s by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by simpa only [add_comm] using (Real.add_one_le_exp (k * (t - s))))
      (Real.exp_nonneg _)
  have hfirst : (1 + k * (t - s)) * e ≤ A * m * s * Real.exp (k * t) := calc
    _ ≤ (1 + k * (t - s)) * (A * m * s * Real.exp (k * s)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = A * m * s * ((1 + k * (t - s)) * Real.exp (k * s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgrow (by positivity)
  have hlast : A * (t - s) * m ≤ A * (t - s) * m * Real.exp (k * t) := by
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg hk (hs.trans hst)))
  linarith only [hfirst, hlast, hstep]

private theorem prefix_and_step_le_mesh {a b : ℝ≥0} {π : List ℝ≥0} (hπ : IsPartition a π) :
    mesh π ≤ mesh (π ++ [b]) ∧ b - a ≤ mesh (π ++ [b]) := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 hπ.2.1
  rw [List.append_assoc, List.singleton_append, mesh_append_cons l [b] a]
  exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _)⟩

private theorem prefix_subset_of_refinement {a b : ℝ≥0}
    {π p r : List ℝ≥0} (hπ : IsPartition a π) (hr : IsPartition (b - a) r)
    (href : ∀ s ∈ π ++ [b], s ∈ p ++ r.tail.map (a + ·)) :
    ∀ s ∈ π, s ∈ p := by
  intro s hs
  rcases List.mem_append.1 (href s (List.mem_append_left _ hs)) with hp | ht
  · exact hp
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    have hu' : 0 < u := by
      have hh := hr.2.2
      rw [hr.eq_zero_cons, List.pairwise_cons] at hh
      exact hh.1 u hu
    exact ((lt_add_of_pos_right a hu').not_ge (hπ.le_of_mem hs)).elim

private theorem refinement_energy [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig)
    {m s : ℝ≥0} {π π' : List ℝ≥0} (hs : s ≤ Λ)
    (hπ : IsPartition s π) (hπ' : IsPartition s π') (href : ∀ t ∈ π, t ∈ π')
    (hm : mesh π ≤ m) :
    let k := varianceRate d C₀
    let A := 2 * (d * k ^ 2 * Real.exp (k * Λ)) * (d * Real.exp (k * Λ))
    energy P (fun ω => eulerProd B π' ω - eulerProd B π ω) ≤
      A * (m : ℝ) * (s : ℝ) * Real.exp (2 * k * s) := by
  let k := varianceRate d C₀
  let A := 2 * (d * k ^ 2 * Real.exp (k * Λ)) * (d * Real.exp (k * Λ))
  have hk : 0 ≤ k := varianceRate_nonneg
  have hA : 0 ≤ A := by dsimp [A]; positivity
  revert π' hs
  revert hm
  refine IsPartition.induction ?_ ?_ hπ
  · intro _ τ _ hτ _
    rw [partition_zero_eq hτ]
    simp [energy, frobNorm, frob]
  · intro a b π hπ hab ih hm π' hb hπ' href
    have ha := hab.le.trans hb
    obtain ⟨p, r, hp, hr, rfl⟩ := hπ'.exists_append_of_mem
      (href a (List.mem_append_left _ hπ.last_mem))
    have hprefix := prefix_subset_of_refinement hπ hr href
    have hmstep := prefix_and_step_le_mesh (b := b) hπ
    have hprev := ih (hmstep.1.trans hm) ha hp hprefix
    let Q := eulerProd B p
    let D := fun ω => Q ω - eulerProd B π ω
    let U := fun ω => B b ω - B a ω
    let W := eulerProd (fun u => B (a + u)) r
    let K := fun ω => W ω - 1 - U ω
    have ht : a + (b - a) = b := add_tsub_cancel_of_le hab.le
    have hta : a + (b - a) ≤ Λ := by rwa [ht]
    have hblock := block_estimates h hta hr
    have hQl : ∀ i j, MemLp (fun ω => Q ω i j) 2 P := by
      simpa only [zero_add, Q] using
        (block_estimates h (a := 0) (t := a) (by simpa only [zero_add] using ha) hp).1
    have hPl : ∀ i j, MemLp (fun ω => eulerProd B π ω i j) 2 P := by
      simpa only [zero_add] using
        (block_estimates h (a := 0) (t := a) (by simpa only [zero_add] using ha) hπ).1
    have hDl (i j : Fin d) : MemLp (fun ω => D ω i j) 2 P := (hQl i j).sub (hPl i j)
    have hUl (i j : Fin d) : MemLp (fun ω => U ω i j) 2 P :=
      h.memLp_increment ha hb i j ENNReal.ofNat_ne_top
    have hKl (i j : Fin d) : MemLp (fun ω => K ω i j) 2 P :=
      ((hblock.1 i j).sub (memLp_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j))).sub (hUl i j)
    have hmQ := measurable_eulerProd_past (B := B) (fun _ hx => hp.le_of_mem hx)
    have hmD := euler_measurable_sub hmQ
      (measurable_eulerProd_past (B := B) (fun _ hx => hπ.le_of_mem hx))
    have hmU := measurable_increment_future (B := B) hab.le hb
    have hmK := euler_measurable_sub
      (euler_measurable_sub (measurable_shifted_product_future (B := B) hr hta)
        (measurable_const (a := 1))) hmU
    have hKm : ∀ i j, ∫ ω, K ω i j ∂P = 0 := by
      simpa only [K, U, W, ht] using hblock.2.2.2.1
    have hrec (ω : Ω) :
        eulerProd B (p ++ r.tail.map (a + ·)) ω - eulerProd B (π ++ [b]) ω =
          D ω + (U ω * D ω + K ω * Q ω) := by
      rw [eulerProd_append B hp.2.1 hr.1, eulerProd_concat B hπ.2.1]
      have hW : eulerProd (fun t ω => B (a + t) ω - B a ω) r ω = W ω :=
        eulerProd_congr (B := fun t ω => B (a + t) ω - B a ω)
          (B' := fun t => B (a + t)) (fun _ _ => sub_sub_sub_cancel_right _ _ _)
      rw [hW]
      simp only [D, U, K, Q, add_mul, sub_mul, mul_sub, one_mul]
      abel
    simp only [hrec]
    have he := energy_two_updates_le (indepFun_of_future_past h ha hmU (hmD.prodMk hmQ))
      (indepFun_of_future_past h ha hmK (hmD.prodMk hmQ)) hUl hKl hDl hQl
      (h.integral_increment ha hb) hKm
    have hUbound : energy P U ≤ k * ((b : ℝ) - a) := energy_increment_le h hab.le hb
    have hKbound : energy P K ≤
        (d * k ^ 2 * Real.exp (k * Λ)) * ((b : ℝ) - a) ^ 2 := by
      simpa only [K, U, W, k, ht, NNReal.coe_sub hab.le] using hblock.2.2.2.2
    have hQbound : energy P Q ≤ d * Real.exp (k * Λ) := by
      have hqa : energy P Q ≤ d * Real.exp (k * a) := by
        simpa only [k, Q, zero_add] using
          (block_estimates h (a := 0) (t := a) (by simpa only [zero_add] using ha) hp).2.1
      exact hqa.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ha) hk))
        (Nat.cast_nonneg _))
    apply advance_error (k := 2 * k) (A := A) (m := (m : ℝ))
      (mul_nonneg (by norm_num) hk) hA m.coe_nonneg a.coe_nonneg (NNReal.coe_le_coe.2 hab.le)
    · exact hprev
    · have hδ : 0 ≤ (b : ℝ) - a := sub_nonneg.2 (NNReal.coe_le_coe.2 hab.le)
      have hδm : (b : ℝ) - a ≤ m := by
        rw [← NNReal.coe_sub hab.le, NNReal.coe_le_coe]
        exact hmstep.2.trans hm
      have h1 := mul_le_mul_of_nonneg_right hUbound (energy_nonneg (P := P) D)
      have h2 := mul_le_mul hKbound hQbound (energy_nonneg (P := P) Q) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hδm (mul_nonneg hA hδ)
      dsimp [A] at h3 ⊢
      nlinarith only [he, h1, h2, h3]

end MatrixChaos.EulerL2

namespace MatrixChaos.IsEulerDriver

open EulerL2

/-- Refinement changes every entry of the Euler product by squared (L^2) error
at most a constant times the coarse mesh, uniformly in the driver and its probability space. -/
theorem exists_sq_sub_le (d : ℕ) (C₀ : ℝ) (Λ : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
      {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}, IsEulerDriver P Λ C₀ B Sig →
      ∀ π π' : List ℝ≥0, IsPartition Λ π → IsPartition Λ π' → (∀ t ∈ π, t ∈ π') →
      ∀ i j, ∫ ω, (eulerProd B π ω - eulerProd B π' ω) i j ^ 2 ∂P ≤ C * mesh π := by
  let k := varianceRate d C₀
  let A := 2 * (d * k ^ 2 * Real.exp (k * Λ)) * (d * Real.exp (k * Λ))
  refine ⟨A * Λ * Real.exp (2 * k * Λ), by dsimp [A]; positivity, ?_⟩
  intro Ω _ P _ B Sig h π π' hπ hπ' href i j
  have hℓ (τ : List ℝ≥0) (hτ : IsPartition Λ τ) (i j : Fin d) :
      MemLp (fun ω => eulerProd B τ ω i j) 2 P := by
    simpa only [zero_add] using
      (block_estimates h (a := 0) (by simp) hτ).1 i j
  have he := entry_sq_le_energy (fun i j => (hℓ π' hπ' i j).sub (hℓ π hπ i j)) i j
  have hmain := refinement_energy h le_rfl hπ hπ' href le_rfl
  change _ ≤ A * (mesh π : ℝ) * (Λ : ℝ) * Real.exp (2 * k * Λ) at hmain
  have hsign (ω : Ω) : (eulerProd B π ω - eulerProd B π' ω) i j ^ 2 =
      (eulerProd B π' ω - eulerProd B π ω) i j ^ 2 := by simp only [Matrix.sub_apply]; ring
  simp only [hsign]
  exact (he.trans hmain).trans_eq (by ring)

end MatrixChaos.IsEulerDriver
