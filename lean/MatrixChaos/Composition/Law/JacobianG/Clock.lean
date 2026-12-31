module

public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Frozen.brownianSL_spec
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Common.Euler.Defs.Brownian
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Law.Convergence
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Brownian Euler products along convergent clocks

Repeated times contribute identity factors. A partition whose endpoint approaches the target can
be cut near the target and completed by one step. The short tails have vanishing squared energy.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

open EulerL2

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Λ : ℝ≥0} {C₀ : ℝ} {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

private theorem clock_mesh_concat {a b : ℝ≥0} {π : List ℝ≥0} (hπ : IsPartition a π) :
    mesh (π ++ [b]) = max (mesh π) (b - a) := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.1 hπ.2.1
  rw [List.append_assoc, List.singleton_append, mesh_append_cons]
  simp

omit [MeasurableSpace Ω] in
private theorem clock_partition (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    {θ : ℕ → ℝ≥0} (h0 : θ 0 = 0) (hm : Monotone θ) {N : ℕ} {δ : ℝ≥0}
    (hs : ∀ k < N, θ (k + 1) ≤ θ k + δ) :
    ∃ π, IsPartition (θ N) π ∧ mesh π ≤ δ ∧ ∀ ω,
      eulerProd B π ω = (((List.range N).map fun k =>
        1 + (B (θ (k + 1)) ω - B (θ k) ω)).reverse).prod := by
  induction N with
  | zero => exact ⟨[0], by rw [h0]; exact ⟨rfl, rfl, List.pairwise_singleton _ _⟩, by simp, fun ω => by simp⟩
  | succ N ih =>
    obtain ⟨π, hπ, hmesh, hp⟩ := ih (fun k hk => hs k (Nat.lt_succ_of_lt hk))
    have hprod (ω : Ω) :
        (((List.range (N + 1)).map fun k =>
          1 + (B (θ (k + 1)) ω - B (θ k) ω)).reverse).prod =
        (1 + (B (θ (N + 1)) ω - B (θ N) ω)) * eulerProd B π ω := by
      rw [hp, List.range_succ, List.map_append, List.reverse_append, List.prod_append]
      simp
    rcases (hm N.le_succ).eq_or_lt with he | he
    · refine ⟨π, he ▸ hπ, hmesh, fun ω => ?_⟩
      rw [hprod, ← he, sub_self, add_zero, one_mul]
    · refine ⟨π ++ [θ (N + 1)], hπ.concat he, ?_, fun ω => ?_⟩
      · rw [clock_mesh_concat hπ, max_le_iff]
        exact ⟨hmesh, tsub_le_iff_left.2 (hs N (Nat.lt_succ_self N))⟩
      · rw [eulerProd_concat B hπ.2.1, hprod]

private theorem clock_exists_cut {U T : ℝ≥0} {π : List ℝ≥0} (hπ : IsPartition U π)
    (hTU : T ≤ U) : ∃ a ∈ π, a ≤ T ∧ T - a ≤ mesh π := by
  revert hTU
  refine IsPartition.induction ?_ ?_ hπ
  · intro h
    exact ⟨0, by simp, zero_le, by simp [le_zero_iff.mp h]⟩
  · intro a b π hπ hab ih hTb
    rw [clock_mesh_concat hπ]
    by_cases hTa : T ≤ a
    · obtain ⟨c, hc, hca, hd⟩ := ih hTa
      exact ⟨c, List.mem_append_left _ hc, hca, hd.trans (le_max_left _ _)⟩
    · exact ⟨a, List.mem_append_left _ hπ.last_mem, le_of_not_ge hTa,
        (tsub_le_tsub_right hTb a).trans (le_max_right _ _)⟩

private theorem clock_partition_complete {U T : ℝ≥0} {π : List ℝ≥0} (hπ : IsPartition U π) :
    ∃ (a : ℝ≥0) (p r r' : List ℝ≥0), a ≤ U ∧ a ≤ T ∧ IsPartition a p ∧
      IsPartition (U - a) r ∧ IsPartition (T - a) r' ∧ π = p ++ r.tail.map (a + ·) ∧
      mesh (p ++ r'.tail.map (a + ·)) ≤ mesh π + (T - U) ∧
      U - a ≤ mesh π + (U - T) ∧ T - a ≤ mesh π + (T - U) := by
  have hc : ∃ a ∈ π, a ≤ T ∧ T - a ≤ mesh π + (T - U) ∧ (U ≤ T → a = U) := by
    by_cases h : U ≤ T
    · exact ⟨U, hπ.last_mem, h, le_add_of_nonneg_left zero_le, fun _ => rfl⟩
    · obtain ⟨a, ha, hat, hg⟩ := clock_exists_cut hπ (le_of_not_ge h)
      exact ⟨a, ha, hat, hg.trans le_self_add, fun h' => (h h').elim⟩
  obtain ⟨a, ha, haT, hgap, heq⟩ := hc
  have haU := hπ.le_of_mem ha
  obtain ⟨p, r, hp, hr, hpr⟩ := hπ.exists_append_of_mem ha
  let r' := if a = T then [0] else [0, T - a]
  have hr' : IsPartition (T - a) r' := by
    rcases haT.eq_or_lt with he | he
    · rw [show r' = [0] by simp [r', he], he, tsub_self]
      exact ⟨rfl, rfl, List.pairwise_singleton _ _⟩
    · rw [show r' = [0, T - a] by simp [r', he.ne]]
      exact ⟨rfl, rfl, by simpa using tsub_pos_of_lt he⟩
  have hm : mesh r' ≤ T - a := by
    unfold r'
    split <;> simp
  have hmp : mesh p ≤ mesh π := by
    rw [hpr, hp.mesh_append hr]
    exact le_max_left _ _
  refine ⟨a, p, r, r', haU, haT, hp, hr, hr', hpr, ?_, ?_, hgap⟩
  · rw [hp.mesh_append hr', max_le_iff]
    exact ⟨hmp.trans le_self_add, hm.trans hgap⟩
  · rcases le_total T U with h | h
    · rw [tsub_eq_zero_of_le h, add_zero] at hgap
      calc U - a = (T - a) + (U - T) := by rw [add_comm, tsub_add_tsub_cancel h haT]
           _ ≤ _ := add_le_add_left hgap _
    · simp [heq h]

private theorem clock_tail_error [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig)
    {a v : ℝ≥0} {p r : List ℝ≥0} (hp : IsPartition a p) (hr : IsPartition v r) (hav : a + v ≤ Λ)
    (i j : Fin d) :
    let D := fun ω => (eulerProd B (p ++ r.tail.map (a + ·)) ω - eulerProd B p ω) i j
    let k := varianceRate d C₀
    MemLp D 2 P ∧ lpNorm D 2 P ≤
      Real.sqrt ((d * (Real.exp (k * v) - 1)) * (d * Real.exp (k * Λ))) := by
  let k := varianceRate d C₀
  let X := eulerProd B p
  let Y := fun ω => eulerProd (fun u => B (a + u)) r ω - 1
  have ha : a ≤ Λ := le_self_add.trans hav
  have hx := block_estimates h (a := 0) (by rwa [zero_add]) hp
  have hy := block_estimates h hav hr
  have hX (i j : Fin d) : MemLp (fun ω => X ω i j) 2 P := by simpa only [X, zero_add] using hx.1 i j
  have hY (i j : Fin d) : MemLp (fun ω => Y ω i j) 2 P :=
    (hy.1 i j).sub (memLp_const ((1 : Matrix (Fin d) (Fin d) ℝ) i j))
  have hind : IndepFun Y X P := indepFun_of_future_past h ha
    (euler_measurable_sub (measurable_shifted_product_future hr hav) measurable_const)
    (measurable_eulerProd_past fun _ ht => hp.le_of_mem ht)
  have he (ω : Ω) : eulerProd B (p ++ r.tail.map (a + ·)) ω - eulerProd B p ω = Y ω * X ω := by
    rw [eulerProd_append B hp.2.1 hr.1]
    have hshift := eulerProd_congr (π := r) (ω := ω) (ω' := ω)
      (B := fun u ω => B (a + u) ω - B a ω) (B' := fun u => B (a + u))
      (fun _ _ => sub_sub_sub_cancel_right _ _ _)
    rw [hshift]
    simp only [X, Y, sub_mul, one_mul]
  have hmem := memLp_indep_mul hind hY hX
  have hxb : energy P X ≤ d * Real.exp (k * Λ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ha) varianceRate_nonneg)) (Nat.cast_nonneg _))
    simpa only [X, k, zero_add] using hx.2.1
  simp only [he]
  refine ⟨hmem i j, ?_⟩
  rw [lpNorm_two_eq_sqrt_integral_sq (hmem i j)]
  apply Real.sqrt_le_sqrt
  exact (entry_sq_le_energy hmem i j).trans ((energy_indep_mul_le hind hY hX).trans
    (mul_le_mul hy.2.2.1 hxb (energy_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg varianceRate_nonneg v.coe_nonneg))))))

private theorem clock_fixed_limit [IsProbabilityMeasure P]
    {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hd : 2 ≤ d)
    (hG : IsSlBrownian P G (1 / 2) (1 / 2)) (T : ℝ≥0) {π : ℕ → List ℝ≥0}
    (hπ : ∀ n, IsPartition T (π n)) (hm : Tendsto (fun n => (mesh (π n) : ℝ)) atTop (𝓝 0)) :
    TendstoInL2 P (fun n => eulerProd (fun u ω => (G u ω)ᵀ) (π n)) atTop
      (fun ω => (brownianSL hG T ω)ᵀ) := by
  let B := fun u ω => (G u ω)ᵀ
  have hB := (hG.transpose hd).isEulerDriver 1 T
  simp only [one_smul] at hB
  obtain ⟨L, _, hL⟩ := hB.exists_limit
  have hleft := hL atTop π (Eventually.of_forall hπ) hm
  let q : ℕ → List ℝ≥0 := fun n => if T = 0 then [0] else uniformPartition T (2 ^ n)
  have hq : ∀ n, IsPartition T (q n) := fun n => by
    rcases eq_or_lt_of_le (zero_le : 0 ≤ T) with he | he
    · rw [show q n = [0] by simp [q, he.symm], ← he]
      exact ⟨rfl, rfl, List.pairwise_singleton _ _⟩
    · simpa only [q, he.ne', ite_false] using isPartition_uniformPartition he (pow_pos two_pos n)
  have hqm : Tendsto (fun n => (mesh (q n) : ℝ)) atTop (𝓝 0) := by
    by_cases he : T = 0
    · simp only [q, he, ite_true, mesh_singleton, NNReal.coe_zero]
      exact tendsto_const_nhds
    · simpa only [q, he, ite_false] using tendsto_mesh_uniformPartition
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℕ))) T
  have href := hL atTop q (Eventually.of_forall hq) hqm
  have hdya := (brownianSL_spec hG T).1
  have hformula (n : ℕ) (ω : Ω) :
      eulerProd B (q n) ω = (eulerProductRight G T (2 ^ n) ω)ᵀ := by
    rw [transpose_eulerProductRight, eulerProduct_eq_eulerProd]
    simp only [B, one_smul]
    by_cases he : T = 0
    · simp [q, he]
    · simp only [q, he, ite_false]
  have htrans : TendstoInL2 P (fun n => eulerProd B (q n)) atTop
      (fun ω => (brownianSL hG T ω)ᵀ) := by
    refine ⟨fun i j => hdya.1 j i, fun i j => ?_⟩
    simpa only [hformula, transpose_apply] using hdya.2 j i
  have hae := href.ae_eq htrans
  refine ⟨htrans.1, fun i j => (hleft.2 i j).congr ?_⟩
  intro n
  exact eLpNorm_congr_ae (hae.mono fun ω hω => congrArg (fun M => eulerProd B (π n) ω i j - M i j) hω)

/-- Right Euler products converge in squared mean when the clock mesh vanishes and its endpoint
converges. This allows flat portions of the clock. -/
theorem tendstoInL2_prod_clock_brownianSL (hd : 2 ≤ d) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {G' : ℝ≥0 → Ω' → Matrix (Fin d) (Fin d) ℝ}
    (hG' : IsSlBrownian P' G' (1 / 2) (1 / 2)) {θ : ℕ → ℕ → ℝ≥0} {N : ℕ → ℕ}
    (hθ0 : ∀ n, θ n 0 = 0) (hθm : ∀ n, Monotone (θ n)) {δ : ℕ → ℝ≥0}
    (hδ : Tendsto δ atTop (𝓝 0)) (hstep : ∀ n, ∀ k < N n, θ n (k + 1) ≤ θ n k + δ n)
    {T : ℝ≥0} (hT : Tendsto (fun n => θ n (N n)) atTop (𝓝 T)) :
    TendstoInL2 P' (fun (n : ℕ) ω => ((List.range (N n)).map fun k =>
      1 + (G' (θ n (k + 1)) ω - G' (θ n k) ω)).prod) atTop (brownianSL hG' T) := by
  let B := fun u ω => (G' u ω)ᵀ
  let U := fun n => θ n (N n)
  choose π hπ hmπ hprod using fun n => clock_partition B (hθ0 n) (hθm n) (hstep n)
  choose a p r r' haU haT hp hr hr' hpr hmesh hgap hgap' using
    fun n => clock_partition_complete (T := T) (hπ n)
  let q := fun n => p n ++ (r' n).tail.map (a n + ·)
  have hq (n : ℕ) : IsPartition T (q n) := by
    simpa only [q, add_tsub_cancel_of_le (haT n)] using (hp n).append (hr' n)
  let η : ℕ → ℝ := fun n => δ n + |(U n : ℝ) - T|
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [η, U, NNReal.coe_zero, sub_self, abs_zero, add_zero] using
      ((NNReal.tendsto_coe.2 hδ).add (((NNReal.tendsto_coe.2 hT).sub_const (T : ℝ)).abs))
  have hgap_real (n : ℕ) (u v : ℝ≥0) (h : u = U n ∧ v = T ∨ u = T ∧ v = U n) :
      ((u - v : ℝ≥0) : ℝ) ≤ |(U n : ℝ) - T| := by
    have habs : |(u : ℝ) - v| = |(U n : ℝ) - T| := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact abs_sub_comm _ _
    rw [← habs]
    by_cases h : v ≤ u
    · rw [NNReal.coe_sub h]
      exact le_abs_self _
    · simp [tsub_eq_zero_of_le (le_of_not_ge h)]
  have hbound (n : ℕ) (w u v : ℝ≥0) (hw : w ≤ mesh (π n) + (u - v))
      (h : u = U n ∧ v = T ∨ u = T ∧ v = U n) : (w : ℝ) ≤ η n :=
    (NNReal.coe_le_coe.2 hw).trans (add_le_add (NNReal.coe_le_coe.2 (hmπ n)) (hgap_real n u v h))
  have hqm : Tendsto (fun n => (mesh (q n) : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hη (fun _ => NNReal.coe_nonneg _)
      (fun n => hbound n _ _ _ (hmesh n) (Or.inr ⟨rfl, rfl⟩))
  have hlim := clock_fixed_limit hd hG' T hq hqm
  let Λ := T + 1
  have hΛ : ∀ᶠ n in atTop, U n ≤ Λ :=
    (hT.eventually_lt_const (lt_add_of_pos_right T one_pos)).mono fun _ h => h.le
  have hB := (hG'.transpose hd).isEulerDriver 1 Λ
  simp only [one_smul] at hB
  let k := varianceRate d (1 ^ 2 * ⨆ i, ⨆ j, ⨆ l, ⨆ m, |isoTensor d (1 / 2) (1 / 2) i j l m|)
  let C := fun v : ℝ => Real.sqrt ((d * (Real.exp (k * v) - 1)) * (d * Real.exp (k * Λ)))
  have hC : Monotone C := by
    intro x y hxy
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hxy varianceRate_nonneg)) 1) (Nat.cast_nonneg _)) (by positivity))
  have hCη : Tendsto (fun n => C (η n)) atTop (𝓝 0) := by
    have hc : Continuous C := by dsimp [C]; fun_prop
    simpa [C, Function.comp_def] using (hc.continuousAt.tendsto.comp hη)
  have htail (i j : Fin d) : Tendsto (fun n => eLpNorm
      (fun ω => (eulerProd B (π n) ω - eulerProd B (q n) ω) i j) 2 P') atTop (𝓝 0) := by
    let f := fun n ω => (eulerProd B (π n) ω - eulerProd B (p n) ω) i j
    let g := fun n ω => (eulerProd B (q n) ω - eulerProd B (p n) ω) i j
    have hf : ∀ᶠ n in atTop, MemLp (f n) 2 P' ∧ lpNorm (f n) 2 P' ≤ C (η n) := by
      filter_upwards [hΛ] with n hn
      have hav : a n + (U n - a n) ≤ Λ := by rwa [add_tsub_cancel_of_le (haU n)]
      obtain ⟨hl, hb⟩ := clock_tail_error hB (hp n) (hr n) hav i j
      have hh := hC (hbound n _ _ _ (hgap n) (Or.inl ⟨rfl, rfl⟩))
      simpa only [f, hpr n] using And.intro hl (hb.trans hh)
    have hg : ∀ᶠ n in atTop, MemLp (g n) 2 P' ∧ lpNorm (g n) 2 P' ≤ C (η n) := by
      refine Eventually.of_forall fun n => ?_
      have hav : a n + (T - a n) ≤ Λ := by rw [add_tsub_cancel_of_le (haT n)]; exact le_self_add
      obtain ⟨hl, hb⟩ := clock_tail_error hB (hp n) (hr' n) hav i j
      exact ⟨hl, hb.trans (hC (hbound n _ _ _ (hgap' n) (Or.inr ⟨rfl, rfl⟩)))⟩
    have tend (l : ℕ → Ω' → ℝ)
        (hl : ∀ᶠ n in atTop, MemLp (l n) 2 P' ∧ lpNorm (l n) 2 P' ≤ C (η n)) :
        Tendsto (fun n => eLpNorm (l n) 2 P') atTop (𝓝 0) :=
      tendsto_eLpNorm_two_zero (hl.mono fun _ h => h.1)
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCη
          (Eventually.of_forall fun _ => lpNorm_nonneg) (hl.mono fun _ h => h.2))
    have hadd := (tend f hf).add (tend g hg)
    rw [add_zero] at hadd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd (fun _ => zero_le) fun n => ?_
    have e : (fun ω => (eulerProd B (π n) ω - eulerProd B (q n) ω) i j) = f n - g n := by
      funext ω
      simp only [f, g, Pi.sub_apply, Matrix.sub_apply]
      ring
    rw [e]
    exact eLpNorm_sub_le one_le_two
  refine ⟨fun i j => hlim.1 j i, fun i j => ?_⟩
  have hadd := (htail j i).add (hlim.2 j i)
  rw [add_zero] at hadd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd (fun _ => zero_le) fun n => ?_
  have e (ω : Ω') : eulerProd B (π n) ω =
      (((List.range (N n)).map fun k =>
        1 + (G' (θ n (k + 1)) ω - G' (θ n k) ω)).prod)ᵀ := by
    rw [hprod n ω, transpose_list_prod, ← List.map_reverse, List.map_map]
    congr 2
    ext k
    simp [B, Function.comp_def, transpose_sub]
  have es : (fun ω => ((List.range (N n)).map fun k =>
      1 + (G' (θ n (k + 1)) ω - G' (θ n k) ω)).prod i j - brownianSL hG' T ω i j) =
      (fun ω => (eulerProd B (π n) ω - eulerProd B (q n) ω) j i) +
      (fun ω => eulerProd B (q n) ω j i - (brownianSL hG' T ω)ᵀ j i) := by
    funext ω
    simp only [e, Matrix.transpose_apply, Matrix.sub_apply, Pi.add_apply]
    ring
  change eLpNorm _ 2 P' ≤ _
  rw [es]
  simpa only [ENNReal.LpAddConst_of_one_le (by norm_num : (1 : ℝ≥0∞) ≤ 2), one_mul] using
    (eLpNorm_add_le' (f := fun ω => (eulerProd B (π n) ω - eulerProd B (q n) ω) j i)
      (g := fun ω => eulerProd B (q n) ω j i - (brownianSL hG' T ω)ᵀ j i) 2 (μ := P'))

end MatrixChaos
