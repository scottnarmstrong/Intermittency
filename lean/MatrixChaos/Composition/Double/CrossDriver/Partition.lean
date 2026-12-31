module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
import MatrixChaos.Common.Euler.L2.Limit

/-! # Euler products on clock images of partitions

A Lipschitz change of clock preserves the vanishing mesh. After the stopping time, a partition
of the remaining interval gives only identity factors.
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {V D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
variable {f : ℝ≥0 → ℝ≥0} {t Λ M : ℝ≥0}

private theorem crossPartition_map (hf0 : f 0 = 0) (hf : StrictMono f)
    {π : List ℝ≥0} (hπ : IsPartition t π) : IsPartition (f t) (π.map f) := by
  refine ⟨?_, ?_, hπ.2.2.map f fun _ _ h => hf h⟩
  · rw [List.head?_map, hπ.1, Option.map_some, hf0]
  · rw [List.getLast?_map, hπ.2.1, Option.map_some]

private theorem crossPartition_mesh
    (hf : ∀ a b, f b - f a ≤ M * (b - a)) (π : List ℝ≥0) :
    mesh (π.map f) ≤ M * mesh π := by
  rw [mesh_le_iff, ← List.map_tail, List.zip_map]
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact (hf q.1 q.2).trans (by gcongr; exact sub_le_mesh hq)

omit [MeasurableSpace Ω] in
private theorem crossPartition_eulerProd (hchange : ∀ u ≤ t, D (f u) = V u)
    {π : List ℝ≥0} (hπ : IsPartition t π) (ω : Ω) :
    eulerProd D (π.map f) ω = eulerProd V π ω := by
  simp only [eulerProd, ← List.map_tail, List.zip_map, ← List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro q hq
  obtain ⟨h₁, h₂⟩ := List.of_mem_zip (List.mem_reverse.1 hq)
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd,
    hchange _ (hπ.le_of_mem h₁), hchange _ (hπ.le_of_mem (List.mem_of_mem_tail h₂))]

omit [MeasurableSpace Ω] in
private theorem crossPartition_uniform {s : ℝ≥0} {N : ℕ} (hN : 0 < N) :
    ∃ π : List ℝ≥0, IsPartition s π ∧ mesh π ≤ s / N ∧
      ∀ ω, eulerProd V π ω = eulerProd V (uniformPartition s N) ω := by
  rcases eq_zero_or_pos s with rfl | hs
  · exact ⟨[0], by exact ⟨rfl, rfl, List.pairwise_singleton _ _⟩, by simp, fun ω => by simp⟩
  · exact ⟨uniformPartition s N, isPartition_uniformPartition hs hN,
      (mesh_uniformPartition s hN).le, fun _ => rfl⟩

/-- The uniform-grid Euler limit in the original clock agrees with that of the stopped driver
in the new clock. -/
theorem crossEuler_tendsto_transformed [IsProbabilityMeasure P] {C : ℝ}
    {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ} (hD : IsEulerDriver P Λ C D Sig)
    (hf0 : f 0 = 0) (hf : StrictMono f) (hLip : ∀ a b, f b - f a ≤ M * (b - a))
    (ht : f t ≤ Λ) (hchange : ∀ u ≤ t, D (f u) = V u)
    (hstop : ∀ s ≥ f t, D s = D (f t)) :
    ∃ L, TendstoInL2 P (fun n : ℕ => eulerProd V (uniformPartition t (2 ^ n))) atTop L ∧
      TendstoInL2 P (fun n : ℕ => eulerProduct D 1 Λ (2 ^ n)) atTop L := by
  choose π hπ hmπ heπ using fun n : ℕ => crossPartition_uniform (V := V) (s := t)
    (N := 2 ^ n) (by positivity)
  choose η hη hmη _ using fun n : ℕ => crossPartition_uniform (V := D) (s := Λ - f t)
    (N := 2 ^ n) (by positivity)
  let ξ (n : ℕ) := ((π n).map f) ++ (η n).tail.map (f t + ·)
  have hmap (n : ℕ) := crossPartition_map hf0 hf (hπ n)
  have hξ (n : ℕ) : IsPartition Λ (ξ n) := by
    simpa only [add_tsub_cancel_of_le ht] using (hmap n).append (hη n)
  have hmξ (n : ℕ) : mesh (ξ n) ≤ max (M * (t / (2 ^ n : ℕ))) ((Λ - f t) / (2 ^ n : ℕ)) := by
    rw [show ξ n = _ from rfl, (hmap n).mesh_append (hη n)]
    exact max_le_max ((crossPartition_mesh hLip _).trans (by gcongr; exact hmπ n)) (hmη n)
  have hprod (n : ℕ) : eulerProd D (ξ n) = eulerProd V (uniformPartition t (2 ^ n)) := by
    funext ω
    rw [show ξ n = _ from rfl, eulerProd_append D (hmap n).2.1 (hη n).1,
      crossPartition_eulerProd hchange (hπ n), heπ n]
    have he : eulerProd (fun u ω => D (f t + u) ω - D (f t) ω) (η n) ω = 1 := by
      unfold eulerProd
      apply List.prod_eq_one
      rintro _ hx
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      simp only [hstop _ le_self_add, sub_self, add_zero]
    rw [he, one_mul]
  have hN : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hdiv (a : ℝ) : Tendsto (fun n : ℕ => a / ((2 ^ n : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
  have hm : Tendsto (fun n => (mesh (ξ n) : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (mesh (ξ n)).coe_nonneg) (fun n => ?_)
      (show Tendsto (fun n => max ((M : ℝ) * ((t : ℝ) / ((2 ^ n : ℕ) : ℝ)))
        (((Λ - f t : ℝ≥0) : ℝ) / ((2 ^ n : ℕ) : ℝ))) atTop (𝓝 0) by
        simpa only [mul_zero, max_self] using ((hdiv t).const_mul (M : ℝ)).max (hdiv (Λ - f t : ℝ≥0)))
    exact_mod_cast hmξ n
  rcases eq_zero_or_pos Λ with rfl | hΛ
  · have hfz : f t = 0 := le_antisymm ht zero_le
    have hz : t = 0 := hf.injective (hfz.trans hf0.symm)
    subst t
    refine ⟨fun _ => 1, ⟨fun _ _ => memLp_const _, fun k l => ?_⟩, ⟨fun _ _ => memLp_const _, fun k l => ?_⟩⟩
    · simp
    · simp [eulerProduct_eq_eulerProd]
  obtain ⟨L, _, hL⟩ := hD.exists_limit
  refine ⟨L, ?_, ?_⟩
  · simpa only [hprod] using hL atTop ξ (.of_forall hξ) hm
  · simpa only [eulerProduct_eq_eulerProd, one_smul] using hL atTop
      (fun n : ℕ => uniformPartition Λ (2 ^ n))
      (.of_forall fun _ => isPartition_uniformPartition hΛ (by positivity))
      (EulerL2.tendsto_mesh_uniformPartition hN Λ)

end MatrixChaos
