module

public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.sepChaos
import MatrixChaos.Frozen.sepChaos_spec
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Law.Convergence
import MatrixChaos.Process.Exist.Drivers

/-! # The time-changed Euler products converge to the separable chaos

The time change `τ ↦ (τ/c) ∧ t` maps the dyadic partitions of `[0, Λ]` to partitions of `[0, t]`,
which are not dyadic and may repeat the time `t`. Removing the repetitions does not change the
product, and the `L²` limit of Euler products does not depend on the partitions
(`sections/08-pf-separable.tex:51`, `H^γ_i(Λ) = E_{u_i}(x_i)`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Separable

variable {d : ℕ} {Ω : Type*}

/-- Repeated times in a nondecreasing list give identity factors, so they can be removed without
increasing the mesh. -/
private theorem double_exists_strict (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) {M : ℝ≥0}
    (l : List ℝ≥0) (a : ℝ≥0) (hl : (a :: l).Pairwise (· ≤ ·)) (hM : mesh (a :: l) ≤ M) :
    ∃ r : List ℝ≥0, (a :: r).Pairwise (· < ·) ∧ (a :: r).getLast? = (a :: l).getLast? ∧
      mesh (a :: r) ≤ M ∧ ∀ ω, eulerProd B (a :: r) ω = eulerProd B (a :: l) ω := by
  induction l generalizing a with
  | nil => exact ⟨[], List.pairwise_singleton _ _, rfl, hM, fun _ => rfl⟩
  | cons b l ih =>
    obtain ⟨hab, hl'⟩ := List.pairwise_cons.1 hl
    rw [mesh_cons_cons, max_le_iff] at hM
    obtain ⟨r, hr, hlast, hmesh, hprod⟩ := ih b hl' hM.2
    rcases (hab b List.mem_cons_self).eq_or_lt with rfl | hlt
    · refine ⟨r, hr, by rw [hlast, List.getLast?_cons_cons], hmesh, fun ω => ?_⟩
      rw [eulerProd_cons_cons, sub_self, add_zero, mul_one, hprod]
    · refine ⟨b :: r, List.pairwise_cons.2 ⟨fun x hx => ?_, hr⟩,
        by rw [List.getLast?_cons_cons, List.getLast?_cons_cons, hlast], ?_, fun ω => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact hlt
        · exact hlt.trans ((List.pairwise_cons.1 hr).1 x hx)
      · rw [mesh_cons_cons]
        exact max_le hM.1 hmesh
      · rw [eulerProd_cons_cons, eulerProd_cons_cons B a b l, hprod]

/-- The image of a uniform partition of `[0, Λ]` under `τ ↦ (τ/c) ∧ t` gives the same product as
a partition of `[0, t]` with mesh at most `Λ/(N c)`. -/
private theorem double_exists_partition (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    {c Λ t : ℝ≥0} (hΛ : 0 < Λ) (ht : t ≤ Λ / c) {N : ℕ} (hN : 0 < N) :
    ∃ π : List ℝ≥0, IsPartition t π ∧ mesh π ≤ Λ / N / c ∧
      ∀ ω, eulerProd (fun τ => B (min (τ / c) t)) (uniformPartition Λ N) ω = eulerProd B π ω := by
  set f : ℝ≥0 → ℝ≥0 := fun τ => min (τ / c) t with hf
  have hfm : Monotone f := fun a b h => by
    simp only [hf]
    gcongr
  have hu := isPartition_uniformPartition hΛ hN
  have hmesh : mesh ((uniformPartition Λ N).map f) ≤ Λ / N / c := by
    rw [mesh_le_iff]
    intro p hp
    rw [← List.map_tail, List.zip_map] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have hq' : q.2 - q.1 ≤ Λ / N := (sub_le_mesh hq).trans_eq (mesh_uniformPartition Λ hN)
    refine le_trans ?_ (show (q.2 - q.1) / c ≤ Λ / N / c by gcongr)
    rw [Prod.map_fst, Prod.map_snd, tsub_le_iff_right]
    simp only [hf]
    rw [← min_add_add_left]
    refine le_min ((min_le_left _ _).trans ?_) ((min_le_right _ _).trans le_add_self)
    rw [← add_div]
    gcongr
    exact le_tsub_add
  have h0 : f 0 = 0 := by simp [hf]
  have hlast : ((uniformPartition Λ N).map f).getLast? = some t := by
    rw [List.getLast?_map, hu.2.1]
    exact congrArg some (min_eq_right ht)
  have hmap : (uniformPartition Λ N).map f = 0 :: ((uniformPartition Λ N).tail.map f) := by
    conv_lhs => rw [hu.eq_zero_cons]
    rw [List.map_cons, h0]
  have hsorted : ((uniformPartition Λ N).map f).Pairwise (· ≤ ·) :=
    hu.2.2.map f fun _ _ h => hfm h.le
  obtain ⟨r, hr, hrlast, hrmesh, hrprod⟩ :=
    double_exists_strict B _ 0 (hmap ▸ hsorted) (hmap ▸ hmesh)
  refine ⟨0 :: r, ⟨rfl, by rw [hrlast, ← hmap, hlast], hr⟩, hrmesh, fun ω => ?_⟩
  rw [hrprod, ← hmap]
  simp only [eulerProd, ← List.map_tail, List.zip_map, ← List.map_reverse, List.map_map,
    Function.comp_def, Prod.map_fst, Prod.map_snd, hf]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The dyadic Euler products on `[0, Λ]` of the driver `τ ↦ β X_{(τ/c) ∧ t}(x)` converge in `L²`
to `E_t(x)`, if `t ≤ Λ/c`. -/
theorem tendstoInL2_eulerProduct_timeChange (hX : IsSepNoise P X σS2 σΩ2 k₀) (β : ℝ)
    {c Λ t : ℝ≥0} (ht : t ≤ Λ / c) (x : EuclideanSpace ℝ (Fin d)) :
    TendstoInL2 P (fun n : ℕ => eulerProduct (fun τ ω => β • X (min (τ / c) t) ω x) 1 Λ (2 ^ n))
      atTop (sepChaos hX β t x) := by
  set D : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun s ω => β • X s ω x with hD
  have hspec := (MatrixChaos.sepChaos_spec hX β t x).1
  simp only [eulerProduct_eq_eulerProd, one_smul] at hspec ⊢
  change TendstoInL2 P (fun n => eulerProd D (uniformPartition t (2 ^ n))) atTop _ at hspec
  change TendstoInL2 P (fun n => eulerProd (fun τ => D (min (τ / c) t))
    (uniformPartition Λ (2 ^ n))) atTop _
  rcases eq_zero_or_pos t with rfl | ht0
  · have h1 (n : ℕ) : eulerProd (fun τ => D (min (τ / c) 0)) (uniformPartition Λ (2 ^ n)) =
        eulerProd D (uniformPartition 0 (2 ^ n)) := by
      funext ω
      rw [eulerProd_uniformPartition_zero]
      refine List.prod_eq_one fun y hy => ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hy
      simp
    simpa only [h1] using hspec
  have hΛ : 0 < Λ := pos_iff_ne_zero.2 fun h => by
    rw [h, zero_div] at ht
    exact ht0.not_ge ht
  choose π hπ hmesh hprod using fun n : ℕ =>
    double_exists_partition D (c := c) hΛ ht (N := 2 ^ n) (by positivity)
  obtain ⟨C, hC⟩ := hX.isEulerDriver_apply β x t
  obtain ⟨L, -, hL⟩ := hC.exists_limit
  have hN : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hdy : TendstoInL2 P (fun n => eulerProd D (uniformPartition t (2 ^ n))) atTop L :=
    hL atTop _ (.of_forall fun n => isPartition_uniformPartition ht0 (by positivity))
      (EulerL2.tendsto_mesh_uniformPartition hN t)
  have hm0 : Tendsto (fun n => (mesh (π n) : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => (Λ : ℝ) / ((2 ^ n : ℕ) : ℝ) / c) atTop (𝓝 0) := by
      simpa only [zero_div, Function.comp_def] using
        ((tendsto_const_nhds (x := (Λ : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.comp hN)).div_const (c : ℝ)
    refine squeeze_zero (fun n => (mesh (π n)).coe_nonneg) (fun n => ?_) hlim
    exact_mod_cast hmesh n
  have hch : TendstoInL2 P (fun n => eulerProd D (π n)) atTop L :=
    hL atTop π (.of_forall hπ) hm0
  have he (n : ℕ) : eulerProd (fun τ => D (min (τ / c) t)) (uniformPartition Λ (2 ^ n)) =
      eulerProd D (π n) := funext (hprod n)
  simp only [he]
  have hae : L =ᵐ[P] sepChaos hX β t x := hdy.ae_eq hspec
  refine ⟨hspec.1, fun i j => (hch.2 i j).congr fun n => eLpNorm_congr_ae ?_⟩
  filter_upwards [hae] with ω hω
  rw [hω]

end MatrixChaos.Separable
