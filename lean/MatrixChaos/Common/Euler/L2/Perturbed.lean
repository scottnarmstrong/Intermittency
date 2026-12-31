module

public import MatrixChaos.Common.Euler.L2.Limit
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Linarith

/-! # Euler products with centred quadratic perturbations -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.EulerL2

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Λ : ℝ≥0} {C₀ : ℝ} {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The product with factors `1 + ΔB + K a b ΔB`, with later factors on the left. -/
@[expose] noncomputable def perturbedEulerProd
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (K : ℝ≥0 → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (π : List ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ((π.zip π.tail).reverse.map fun p =>
    let U := B p.2 ω - B p.1 ω
    1 + U + K p.1 p.2 U).prod

private theorem zip_concat {a b : ℝ≥0} {π : List ℝ≥0} (hπ : IsPartition a π) :
    (π ++ [b]).zip (π ++ [b]).tail = π.zip π.tail ++ [(a,b)] := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 hπ.2.1
  rw [List.append_assoc, List.singleton_append, partition_zip_tail_append_cons]
  rfl

omit [MeasurableSpace Ω] in
private theorem perturbed_concat {a b : ℝ≥0} {π : List ℝ≥0} (hπ : IsPartition a π)
    (K : ℝ≥0 → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) :
    perturbedEulerProd B K (π ++ [b]) ω =
      (1 + (B b ω - B a ω) + K a b (B b ω - B a ω)) * perturbedEulerProd B K π ω := by
  simp [perturbedEulerProd, zip_concat hπ]

omit [MeasurableSpace Ω] in
private theorem perturbed_measurable_past
    {K : ℝ≥0 → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hmK : ∀ a b, Measurable (K a b)) {s : ℝ≥0} {π : List ℝ≥0} (hπ : IsPartition s π) :
    Measurable[MeasurableSpace.comap (fun ω (u : Set.Iic s) => B u ω - B 0 ω) inferInstance]
      (perturbedEulerProd B K π) := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have heq : perturbedEulerProd B K π = fun ω =>
      (((π.zip π.tail).reverse.map fun p => fun ω =>
        1 + (B p.2 ω - B p.1 ω) + K p.1 p.2 (B p.2 ω - B p.1 ω)).map
          fun f => f ω).prod := by
    funext ω
    simp [perturbedEulerProd, Function.comp_def]
  rw [heq]
  refine List.measurable_fun_prod _ fun f hf => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
  have hm := List.of_mem_zip (List.mem_reverse.1 hp)
  have he (u : Set.Iic s) := (measurable_pi_apply u).comp
    (comap_measurable fun ω (u : Set.Iic s) => B u ω - B 0 ω)
  have hu := euler_measurable_sub (he ⟨p.2, hπ.le_of_mem (List.mem_of_mem_tail hm.2)⟩)
    (he ⟨p.1, hπ.le_of_mem hm.1⟩)
  simp only [Function.comp_apply, sub_sub_sub_cancel_right] at hu
  exact (hu.const_add 1).fun_add ((hmK _ _).comp hu)

private theorem perturbed_energy [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig)
    {K : ℝ≥0 → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ}
    (hmK : ∀ a b, Measurable (K a b)) {C₁ : ℝ} {s m : ℝ≥0} {π : List ℝ≥0}
    (hs : s ≤ Λ) (hπ : IsPartition s π) (hm : mesh π ≤ m)
    (hlK : ∀ p ∈ π.zip π.tail, ∀ i j,
      MemLp (fun ω => K p.1 p.2 (B p.2 ω - B p.1 ω) i j) 2 P)
    (hmean : ∀ p ∈ π.zip π.tail, ∀ i j, ∫ ω, K p.1 p.2 (B p.2 ω - B p.1 ω) i j ∂P = 0)
    (hvar : ∀ p ∈ π.zip π.tail, energy P (fun ω => K p.1 p.2 (B p.2 ω - B p.1 ω)) ≤
      C₁ * ((p.2 : ℝ) - p.1) ^ 2) :
    let k := varianceRate d C₀
    let A := 2 * max C₁ 0 * (d * Real.exp (k * Λ))
    let g := 4 * (k + max C₁ 0 * Λ)
    (∀ i j, MemLp (fun ω => perturbedEulerProd B K π ω i j) 2 P) ∧
      energy P (fun ω => perturbedEulerProd B K π ω - eulerProd B π ω) ≤
        A * (m : ℝ) * (s : ℝ) * Real.exp (g * s) := by
  let k := varianceRate d C₀
  let c := max C₁ 0
  let A := 2 * c * (d * Real.exp (k * Λ))
  let g := 4 * (k + c * Λ)
  have hk : 0 ≤ k := varianceRate_nonneg
  have hc : 0 ≤ c := le_max_right _ _
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  revert hs hm hlK hmean hvar
  refine IsPartition.induction ?_ ?_ hπ
  · intro _ _ _ _ _
    simp [perturbedEulerProd, memLp_const, energy, frobNorm, frob]
  · intro a b π hπ hab ih hb hm hlK hmean hvar
    have ha := hab.le.trans hb
    have hp : (a, b) ∈ (π ++ [b]).zip (π ++ [b]).tail := by rw [zip_concat hπ]; simp
    have hprefix p (hp' : p ∈ π.zip π.tail) : p ∈ (π ++ [b]).zip (π ++ [b]).tail := by
      rw [zip_concat hπ]
      exact List.mem_append_left _ hp'
    have hm' : mesh π ≤ m := mesh_le_iff.2 fun p hp' => mesh_le_iff.1 hm p (hprefix p hp')
    have habm : b - a ≤ m := mesh_le_iff.1 hm _ hp
    obtain ⟨hPl, hprev⟩ := ih ha hm' (fun p hp' => hlK p (hprefix p hp'))
      (fun p hp' => hmean p (hprefix p hp')) (fun p hp' => hvar p (hprefix p hp'))
    let Q := eulerProd B π
    let R := perturbedEulerProd B K π
    let D := fun ω => R ω - Q ω
    let U := fun ω => B b ω - B a ω
    let V := fun ω => K a b (U ω)
    let W := fun ω => U ω + V ω
    have hQ := block_estimates h (a := 0) (by simpa only [zero_add] using ha) hπ
    have hQl : ∀ i j, MemLp (fun ω => Q ω i j) 2 P := by simpa only [Q, zero_add] using hQ.1
    have hEQa : energy P Q ≤ d * Real.exp (k * a) := by
      simpa only [Q, k, zero_add] using hQ.2.1
    have hEQ : energy P Q ≤ d * Real.exp (k * Λ) :=
      hEQa.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ha) hk))
        (Nat.cast_nonneg _))
    have hDl (i j : Fin d) : MemLp (fun ω => D ω i j) 2 P := (hPl i j).sub (hQl i j)
    have hUl (i j : Fin d) : MemLp (fun ω => U ω i j) 2 P :=
      h.memLp_increment ha hb i j ENNReal.ofNat_ne_top
    have hVl (i j : Fin d) : MemLp (fun ω => V ω i j) 2 P := hlK _ hp i j
    have hWl (i j : Fin d) : MemLp (fun ω => W ω i j) 2 P := (hUl i j).add (hVl i j)
    have hVm (i j : Fin d) : ∫ ω, V ω i j ∂P = 0 := hmean _ hp i j
    have hWm (i j : Fin d) : ∫ ω, W ω i j ∂P = 0 := by
      simp only [W, Matrix.add_apply]
      rw [integral_add ((hUl i j).integrable one_le_two) ((hVl i j).integrable one_le_two),
        show ∫ ω, U ω i j ∂P = 0 from h.integral_increment ha hb i j, hVm, add_zero]
    have hmU := measurable_increment_future (B := B) hab.le hb
    have hmV := (hmK a b).comp hmU
    have : MeasurableAdd₂ (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (MeasurableAdd₂ (Fin d → Fin d → ℝ))
    have hmW : Measurable[MeasurableSpace.comap
        (fun ω (v : Set.Icc a Λ) => B v ω - B a ω) inferInstance] W := hmU.fun_add hmV
    have hmR := perturbed_measurable_past (B := B) hmK hπ
    have hmQ := measurable_eulerProd_past (B := B) fun _ hx => hπ.le_of_mem hx
    have hmD := euler_measurable_sub hmR hmQ
    have hWR : IndepFun W R P := indepFun_of_future_past h ha hmW hmR
    have hRnext (ω : Ω) : perturbedEulerProd B K (π ++ [b]) ω = R ω + W ω * R ω := by
      rw [perturbed_concat hπ, add_assoc (1 : Matrix (Fin d) (Fin d) ℝ),
        add_mul, one_mul]
    have hDnext (ω : Ω) :
        perturbedEulerProd B K (π ++ [b]) ω - eulerProd B (π ++ [b]) ω =
          D ω + (W ω * D ω + V ω * Q ω) := by
      rw [hRnext, eulerProd_concat B hπ.2.1]
      simp only [D, Q, W, U, add_mul, one_mul, mul_sub]
      abel
    refine ⟨fun i j => ?_, ?_⟩
    · simp only [hRnext, Matrix.add_apply]
      exact (hPl i j).add (memLp_indep_mul hWR hWl hPl i j)
    · simp only [hDnext]
      have he : energy P (fun ω => D ω + (W ω * D ω + V ω * Q ω)) ≤
          (1 + 2 * energy P W) * energy P D + 2 * energy P V * energy P Q :=
        energy_two_updates_le (indepFun_of_future_past h ha hmW (hmD.prodMk hmQ))
        (indepFun_of_future_past h ha hmV (hmD.prodMk hmQ)) hWl hVl hDl hQl hWm hVm
      have hδ : 0 ≤ (b : ℝ) - a := sub_nonneg.2 (NNReal.coe_le_coe.2 hab.le)
      have hδm : (b : ℝ) - a ≤ m := by rw [← NNReal.coe_sub hab.le, NNReal.coe_le_coe]; exact habm
      have hδΛ : (b : ℝ) - a ≤ Λ := by linarith only [NNReal.coe_le_coe.2 hb, a.coe_nonneg]
      have hUv : energy P U ≤ k * ((b : ℝ) - a) := energy_increment_le h hab.le hb
      have hVv : energy P V ≤ c * ((b : ℝ) - a) ^ 2 :=
        (hvar _ hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      have hVV := mul_le_mul_of_nonneg_left hδΛ (mul_nonneg hc hδ)
      have hWv : 2 * energy P W ≤ g * ((b : ℝ) - a) := by
        dsimp only [g]
        nlinarith only [energy_add_le hUl hVl, hUv, hVv, hVV]
      have h₁ := mul_le_mul_of_nonneg_right hWv (energy_nonneg (P := P) D)
      have h₂ := mul_le_mul hVv hEQ (energy_nonneg (P := P) Q) (by positivity)
      have h₃ := mul_le_mul_of_nonneg_left hδm (mul_nonneg hA hδ)
      apply advance_error hg hA m.coe_nonneg a.coe_nonneg (NNReal.coe_le_coe.2 hab.le)
      · exact hprev
      · dsimp [A] at h₃ ⊢
        nlinarith only [he, h₁, h₂, h₃]

end MatrixChaos.EulerL2

namespace MatrixChaos.IsEulerDriver

open EulerL2

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Λ : ℝ≥0} {C₀ : ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- Borel perturbations of each increment with centred (L^2) error of order the step length
leave the vanishing-mesh Euler limit unchanged. -/
theorem tendstoInL2_perturbed [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig)
    {ι : Type*} {l : Filter ι} {π : ι → List ℝ≥0}
    {L : Ω → Matrix (Fin d) (Fin d) ℝ} (C₁ : ℝ)
    (K : ι → ℝ≥0 → ℝ≥0 → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hKm : ∀ n a b, Measurable (K n a b))
    (hπ : ∀ᶠ n in l, IsPartition Λ (π n))
    (hmesh : Tendsto (fun n => (mesh (π n) : ℝ)) l (𝓝 0))
    (hL : TendstoInL2 P (fun n => eulerProd B (π n)) l L)
    (hK : ∀ᶠ n in l, ∀ p ∈ (π n).zip (π n).tail,
      (∀ i j, MemLp (fun ω => K n p.1 p.2 (B p.2 ω - B p.1 ω) i j) 2 P) ∧
      (∀ i j, ∫ ω, K n p.1 p.2 (B p.2 ω - B p.1 ω) i j ∂P = 0) ∧
      energy P (fun ω => K n p.1 p.2 (B p.2 ω - B p.1 ω)) ≤ C₁ * ((p.2 : ℝ) - p.1) ^ 2) :
    TendstoInL2 P (fun n => perturbedEulerProd B (K n) (π n)) l L := by
  refine ⟨hL.1, fun i j => ?_⟩
  let f := fun n ω => (perturbedEulerProd B (K n) (π n) ω - eulerProd B (π n) ω) i j
  let k := varianceRate d C₀
  let A := 2 * max C₁ 0 * (d * Real.exp (k * Λ))
  let g := 4 * (k + max C₁ 0 * Λ)
  let C := A * Λ * Real.exp (g * Λ)
  have hsmall : ∀ᶠ n in l, MemLp (f n) 2 P ∧
      lpNorm (f n) 2 P ≤ Real.sqrt (C * mesh (π n)) := by
    filter_upwards [hπ, hK] with n hn hKn
    have he := perturbed_energy h (hKm n) le_rfl hn le_rfl
      (fun p hp => (hKn p hp).1) (fun p hp => (hKn p hp).2.1) (fun p hp => (hKn p hp).2.2)
    have hEl := (block_estimates h (a := 0) (by simp) hn).1
    have hfl (i j : Fin d) : MemLp (fun ω =>
        (perturbedEulerProd B (K n) (π n) ω - eulerProd B (π n) ω) i j) 2 P :=
      (he.1 i j).sub (by simpa only [zero_add] using hEl i j)
    refine ⟨hfl i j, ?_⟩
    rw [lpNorm_two_eq_sqrt_integral_sq (hfl i j)]
    apply Real.sqrt_le_sqrt
    exact (entry_sq_le_energy hfl i j).trans (he.2.trans_eq (by dsimp only [C, g, A, k]; ring))
  have hnorm := tendsto_eLpNorm_two_zero (hsmall.mono fun _ hn => hn.1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero, Real.sqrt_zero] using (hmesh.const_mul C).sqrt)
      (Eventually.of_forall fun _ => lpNorm_nonneg) (hsmall.mono fun _ hn => hn.2))
  have ht := hnorm.add (hL.2 i j)
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun n => ?_
  have hsplit : (fun ω => perturbedEulerProd B (K n) (π n) ω i j - L ω i j) =
      f n + (fun ω => eulerProd B (π n) ω i j - L ω i j) := by
    funext ω
    simp only [f, Matrix.sub_apply, Pi.add_apply]
    ring
  rw [hsplit]
  exact eLpNorm_add_le one_le_two

end MatrixChaos.IsEulerDriver
