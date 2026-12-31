module

public import MatrixChaos.Composition.Smooth.Limits.Iterate
import MatrixChaos.Composition.Smooth.Limits.Limit
import MatrixChaos.Composition.Smooth.Limits.Taylor

/-! # The `L^p` limits of the derivatives of the Euler compositions

For `h : IsFlowDriverK k` and `1 ≤ m ≤ k`: the derivatives `D^mφ^π(x)` converge in every finite `L^p`
along every sequence of partitions of `[s, t]` with mesh tending to `0`, to a jointly measurable field
`L`, which satisfies the two-point bound `E ‖L(x) - L(y)‖^q ≤ C ‖x - y‖^q` for every `q ≥ 2`
(`sections/07-pf-composition.tex:3`, Kun86 Cor 2.4.5). The bound is the Fatou limit of the two-point bound for
the schemes, which follows from the uniform `L^q` bound on `D^{m+1}φ^π`.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ s t : ℝ≥0} {k : ℕ}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {b : ℝ≥0 → ℝ≥0 → ℝ} {κ : ℝ≥0 → ℝ}

/-- **`L^p` limit of `D^mφ^π`, `1 ≤ m ≤ k`, and its two-point bound.** The limit `L` is jointly
measurable, in every finite `L^p` at every point, and is the `L^p` limit of
`iteratedFDeriv ℝ m (flowEuler V b (π n) ω) x` along every family of partitions of `[s, t]` with mesh
tending to `0`; and `E ‖L(x) - L(y)‖^q ≤ C ‖x - y‖^q` for every `q ≥ 2`. -/
theorem IsFlowDriverK.exists_limit_iteratedFDeriv [IsProbabilityMeasure P]
    (h : IsFlowDriverK k P 𝓕 s₀ Λ V) (hκ : Continuous κ)
    (hb : ∀ a a', a ≤ a' → ∃ τ ∈ Icc a a', b a a' = κ τ)
    (hs : s₀ ≤ s) (hst : s ≤ t) (ht : t ≤ Λ) {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    ∃ L : Ω → EuclideanSpace ℝ (Fin d) →
        ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)),
      StronglyMeasurable (Function.uncurry L) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (p : ℝ≥0∞), p ≠ ⊤ → MemLp (fun ω => L ω x) p P ∧
        ∀ {ι : Type*} (l : Filter ι) (π : ι → List ℝ≥0),
          (∀ᶠ n in l, IsFlowPartition s t (π n)) → Tendsto (fun n => (mesh (π n) : ℝ)) l (𝓝 0) →
          Tendsto (fun n => eLpNorm (fun ω => iteratedFDeriv ℝ m (flowEuler V b (π n) ω) x -
            L ω x) p P) l (𝓝 0)) ∧
      ∀ q : ℕ, 2 ≤ q → ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
        Integrable (fun ω => ‖L ω x - L ω y‖ ^ q) P ∧
        ∫ ω, ‖L ω x - L ω y‖ ^ q ∂P ≤ C * ‖x - y‖ ^ q := by
  have hξ (n : ℕ) : IsFlowPartition s t (gridOn s t (n + 1)) := isFlowPartition_gridOn hst n.succ_pos
  have hξm := tendsto_mesh_gridOn (tendsto_add_atTop_nat 1) s t
  obtain ⟨L, hLm, hL⟩ := exists_limit_of_cauchy (Q := IsFlowPartition s t)
    (μ := fun π => (mesh π : ℝ))
    (J := fun π ω x => iteratedFDeriv ℝ m (flowEuler V b π ω) x)
    (fun π => h.stronglyMeasurable_iteratedFDeriv_flowEuler (by omega) b π)
    (fun π hπ x q hq => h.memLp_iteratedFDeriv_flowEuler hκ hb hs ht hπ hm1 (by omega) hq x)
    ⟨fun n => gridOn s t (n + 1), hξ, hξm⟩
    (fun q hq ε hε => h.eLpNorm_iteratedFDeriv_cauchy hκ hb hs hst ht hq m hm1 hmk ε hε)
  refine ⟨L, hLm, fun x p hp => hL x p hp, fun q hq => ?_⟩
  obtain ⟨B, hB⟩ := exists_bound_flowMultiplier (s₀ := s₀) (Λ := Λ) hκ hb
  obtain ⟨A, hA0, hA⟩ := h.exists_lintegral_iteratedFDeriv_sub_le B hq
  refine ⟨A, hA0, fun x y => ?_⟩
  have hq0 : 0 < q := by omega
  have hqne : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
  have hAy : 0 ≤ A * ‖x - y‖ ^ q := by positivity
  let J (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) (ω : Ω) :=
    iteratedFDeriv ℝ m (flowEuler V b (gridOn s t (n + 1)) ω) z
  have hJ (n : ℕ) (z : EuclideanSpace ℝ (Fin d)) : AEStronglyMeasurable (J n z) P :=
    ((h.stronglyMeasurable_iteratedFDeriv_flowEuler (by omega) b _).comp_measurable
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hLx := hL x q hqne
  have hLy := hL y q hqne
  have hconv (z : EuclideanSpace ℝ (Fin d)) :
      Tendsto (fun n : ℕ => eLpNorm (fun ω => J n z ω - L ω z) q P) atTop (𝓝 0) := by
    have := (hL z q hqne).2 (Filter.map ULift.up (atTop : Filter ℕ))
      (fun n : ULift.{_} ℕ => gridOn s t (n.down + 1)) (Eventually.of_forall fun n => hξ n.down)
      (tendsto_map'_iff.2 hξm)
    exact tendsto_map'_iff.1 this
  have hn (n : ℕ) : eLpNorm (fun ω => J n x ω - J n y ω) q P ≤
      ENNReal.ofReal ((A * ‖x - y‖ ^ q) ^ (q : ℝ)⁻¹) :=
    eLpNorm_le_of_lintegral_pow_le ((hJ n x).sub (hJ n y)) hq0 hAy
      (hA b hB _ (hξ n).2.2 (fun _ hu => mem_Icc_of_isFlowPartition (hξ n) hs ht hu) m hm1 hmk x y)
  have h1q : (1 : ℝ≥0∞) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hlim : eLpNorm (fun ω => L ω x - L ω y) q P ≤
      ENNReal.ofReal ((A * ‖x - y‖ ^ q) ^ (q : ℝ)⁻¹) := by
    have hT : Tendsto (fun n => eLpNorm (fun ω => J n x ω - L ω x) q P +
        ENNReal.ofReal ((A * ‖x - y‖ ^ q) ^ (q : ℝ)⁻¹) + eLpNorm (fun ω => J n y ω - L ω y) q P)
        atTop (𝓝 (0 + ENNReal.ofReal ((A * ‖x - y‖ ^ q) ^ (q : ℝ)⁻¹) + 0)) :=
      ((hconv x).add tendsto_const_nhds).add (hconv y)
    rw [zero_add, add_zero] at hT
    refine ge_of_tendsto' hT fun n => ?_
    have e : (fun ω => L ω x - L ω y) =
        -(fun ω => (J n x ω - L ω x) - (J n y ω - L ω y)) + fun ω => J n x ω - J n y ω := by
      funext ω; simp only [Pi.add_apply, Pi.neg_apply]; abel
    rw [e]
    refine (eLpNorm_add_le h1q).trans ?_
    rw [eLpNorm_neg, add_assoc, add_comm (ENNReal.ofReal _), ← add_assoc]
    exact add_le_add (eLpNorm_sub_le h1q) (hn n)
  have hmx : MemLp (fun ω => L ω x - L ω y) q P := (hLx.1).sub hLy.1
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  refine integrable_integral_pow_le_of_lintegral_le hmx.aestronglyMeasurable hAy ?_ |> fun r => ⟨r.1, r.2⟩
  refine (lintegral_pow_le_of_eLpNorm_le hmx.aestronglyMeasurable hq0 hlim).trans_eq ?_
  rw [Real.rpow_inv_natCast_pow hAy hq0.ne']

end MatrixChaos
