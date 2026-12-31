module

public import IntermittentField.Genealogy.Hierarchical.Cmp
public import IntermittentField.Frozen.tendsto_cells_translated
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Genealogy.Descent.Point

/-! # The uniform point of `A_r` and the contradiction argument through Theorem 3.6(a) (`06:117`)

If `ε₀ |□_{m-2}| ≤ ∫ H(r)` for a function `F ≤ B`, the uniform law on `A_r = {x | x + r_v ∈ □_{m-2} ∀ v}` is a
probability measure with density at most `(B/ε₀) |□_{m-2}|⁻¹` on `□_{m-2}`, and the average of `F` over the
cells of the points `x + r_v` is at least `ε₀` (`gnhier_unif`). With `Φ(q) = E g(cell matrices of the cells q) - ḡ`,
`gnhier_core`: for offsets in sets `𝓡_N` on which the heights of the pair scales are within `ε_N → 0` of
`λ_{vw}`, the averages `J_N(r)` of `|Φ|²` over the points `x + r_v` are eventually below every `ε₀ > 0`,
uniformly in `r ∈ 𝓡_N`: otherwise the uniform points of `A_{r_k - r_k(o')}` satisfy the hypotheses of
Theorem 3.6(a) and `E |Φ|² ≥ ε₀`. -/

public section

open MeasureTheory ProbabilityTheory AnomalousScaling Homogenization Filter Topology Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d V : ℕ}

/-- The set `A_r` of the points `x` with `x + r_v ∈ □_{m-2}` for every `v`. -/
@[expose] def gnhierA (m : ℤ) (r : Fin V → Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ v, x + r v ∈ cube 0 (m - 2)}

theorem gnhier_measurableSet_A (m : ℤ) (r : Fin V → Fin d → ℝ) : MeasurableSet (gnhierA m r) := by
  have : gnhierA m r = ⋂ v, (fun x ↦ x + r v) ⁻¹' cube 0 (m - 2) := by ext; simp [gnhierA]
  rw [this]
  exact MeasurableSet.iInter fun v ↦ (measurable_id.add_const _) (gnsplit_measurableSet_cube _ _)

theorem gnhier_A_subset {m : ℤ} {r : Fin V → Fin d → ℝ} {o : Fin V} (ho : r o = 0) :
    gnhierA m r ⊆ cube 0 (m - 2) := fun x hx ↦ by simpa [ho] using hx o

theorem gnhier_unif {m : ℤ} {n : Fin V → ℤ} {F : (Fin V → Fin d → ℤ) → ℝ≥0∞} {B ε₀ : ℝ}
    (hB : 0 < B) (hε : 0 < ε₀) (hF : ∀ q, F q ≤ ENNReal.ofReal B)
    {r : Fin V → Fin d → ℝ} {o : Fin V} (ho : r o = 0)
    (hJ : ENNReal.ofReal ε₀ * volume (cube (0 : Fin d → ℝ) (m - 2)) ≤
      ∫⁻ x, gnhierH m n F r x) :
    IsProbabilityMeasure ((volume (gnhierA m r))⁻¹ • volume.restrict (gnhierA m r)) ∧
    (volume (gnhierA m r))⁻¹ • volume.restrict (gnhierA m r) ≤
      (ENNReal.ofReal (B / ε₀) * (volume (cube (0 : Fin d → ℝ) (m - 2)))⁻¹) •
        volume.restrict (cube (0 : Fin d → ℝ) (m - 2)) ∧
    (∀ v, ∀ᵐ u ∂((volume (gnhierA m r))⁻¹ • volume.restrict (gnhierA m r)),
      u + r v ∈ cube (0 : Fin d → ℝ) (m - 2)) ∧
    ENNReal.ofReal ε₀ ≤ ∫⁻ u, F (fun v ↦ cellOf (n v) (u + r v))
      ∂((volume (gnhierA m r))⁻¹ • volume.restrict (gnhierA m r)) := by
  classical
  set A := gnhierA m r with hA
  set Q := cube (0 : Fin d → ℝ) (m - 2) with hQ
  have hAm : MeasurableSet A := gnhier_measurableSet_A m r
  obtain ⟨hQ0, hQt⟩ := gnhier_volume_cube_ne (d := d) (l := m - 2)
  have hHA : ∀ x, gnhierH m n F r x =
      A.indicator (fun x ↦ F (fun v ↦ cellOf (n v) (x + r v))) x := fun x ↦ by
    by_cases hx : ∀ v, x + r v ∈ cube (0 : Fin d → ℝ) (m - 2)
    · rw [Set.indicator_of_mem (show x ∈ A from hx)]; simp only [gnhierH, hx, implies_true, ite_true]
    · rw [Set.indicator_of_notMem (show x ∉ A from hx)]; simp only [gnhierH, hx, ite_false]
  have hint : ∫⁻ x, gnhierH m n F r x = ∫⁻ x in A, F (fun v ↦ cellOf (n v) (x + r v)) := by
    rw [← lintegral_indicator hAm]; exact lintegral_congr hHA
  have hAle : A ≤ Q := gnhier_A_subset ho
  have hvA_le : volume A ≤ volume Q := measure_mono hAle
  have hup : ∫⁻ x in A, F (fun v ↦ cellOf (n v) (x + r v)) ≤ ENNReal.ofReal B * volume A := by
    calc _ ≤ ∫⁻ _ in A, ENNReal.ofReal B := lintegral_mono fun _ ↦ hF _
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hlow : ENNReal.ofReal ε₀ * volume Q ≤ ENNReal.ofReal B * volume A := hJ.trans (hint ▸ hup)
  have hAt : volume A ≠ ⊤ := ne_top_of_le_ne_top hQt hvA_le
  have hA0 : volume A ≠ 0 := by
    intro h0
    rw [h0, mul_zero, nonpos_iff_eq_zero] at hlow
    exact (mul_ne_zero (ENNReal.ofReal_pos.2 hε).ne' hQ0) hlow
  have hBn : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.2 hB).ne'
  have h1 : ENNReal.ofReal (ε₀ / B) * volume Q ≤ volume A := by
    calc ENNReal.ofReal (ε₀ / B) * volume Q = (ENNReal.ofReal B)⁻¹ * (ENNReal.ofReal ε₀ * volume Q) := by
          rw [ENNReal.ofReal_div_of_pos hB, div_eq_mul_inv]; ring
      _ ≤ (ENNReal.ofReal B)⁻¹ * (ENNReal.ofReal B * volume A) := by gcongr
      _ = volume A := by rw [← mul_assoc, ENNReal.inv_mul_cancel hBn ENNReal.ofReal_ne_top, one_mul]
  have hcB : (volume A)⁻¹ ≤ ENNReal.ofReal (B / ε₀) * (volume Q)⁻¹ := by
    have : ENNReal.ofReal (B / ε₀) * (volume Q)⁻¹ = (ENNReal.ofReal (ε₀ / B) * volume Q)⁻¹ := by
      rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (div_pos hε hB)).ne')
        (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_inv_of_pos (div_pos hε hB), inv_div]
    rw [this]; exact ENNReal.inv_le_inv.2 h1
  refine ⟨⟨?_⟩, ?_, fun v ↦ ?_, ?_⟩
  · rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hA0 hAt]
  · refine Measure.le_iff'.2 fun s ↦ ?_
    simp only [Measure.smul_apply, Measure.restrict_apply' hAm, smul_eq_mul]
    rw [Measure.restrict_apply' (gnsplit_measurableSet_cube _ _)]
    exact mul_le_mul' hcB (measure_mono (Set.inter_subset_inter_right _ hAle))
  · exact Measure.ae_smul_measure ((ae_restrict_iff' hAm).2 (Filter.Eventually.of_forall fun x hx ↦ hx v)) _
  · rw [lintegral_smul_measure, smul_eq_mul, ← hint]
    calc ENNReal.ofReal ε₀ = (volume A)⁻¹ * volume A * ENNReal.ofReal ε₀ := by
          rw [ENNReal.inv_mul_cancel hA0 hAt, one_mul]
      _ ≤ (volume A)⁻¹ * (volume Q * ENNReal.ofReal ε₀) := by
          rw [mul_assoc]; gcongr
      _ ≤ _ := by rw [mul_comm (volume Q)]; gcongr

/-- The error `E g(cell matrices of the cells q) - ḡ`. -/
@[expose] noncomputable def gnhierPhi [NeZero d] (M : ABKModel d) (m : ℤ) (n : Fin V → ℤ)
    (g : (Fin V → Mat d × Mat d) → ℝ) (gb : ℝ) (q : Fin V → Fin d → ℤ) : ℝ :=
  ∫ ω, g (hierX M m n (q, ω)) ∂M.P.toMeasure - gb

/-- The limit points `Y` of the statement of Theorem 3.6(b). -/
@[expose] noncomputable def gnhierY {Ω₁ : Type*} (T : MatrixChaos.RootedMetricTree V)
    (lam : Fin V → ℝ) (Ξ : Sym2 T.V → Ω₁ → Mat d) (ω : Ω₁) (v : Fin V) : Mat d × Mat d :=
  (T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v),
    Real.exp (-lam v) • ((T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v)).transpose *
      T.edgeProduct (fun E ↦ Ξ E ω) (T.mark v)))

theorem gnhier_inv_vol_cube (l : ℤ) :
    (volume (cube (0 : Fin d → ℝ) l))⁻¹ = ENNReal.ofReal ((3 : ℝ) ^ (-((d : ℤ) * l))) := by
  rw [gnhier_volume_cube, ← ENNReal.ofReal_pow (zpow_pos (by norm_num) _).le,
    ← ENNReal.ofReal_inv_of_pos (pow_pos (zpow_pos (by norm_num) _) _)]
  congr 1
  rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, mul_comm]

theorem gnhier_abs_integral_bcf {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [TopologicalSpace E] (g : E →ᵇ ℝ) (f : α → E) :
    |∫ ω, g (f ω) ∂μ| ≤ ‖g‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω ↦ g (f ω)) (C := ‖g‖)
    (Filter.Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _)

theorem gnhier_phi_bound [NeZero d] (M : ABKModel d) (m : ℤ) (n : Fin V → ℤ)
    (g : (Fin V → Mat d × Mat d) →ᵇ ℝ) (gb : ℝ) (hgb : |gb| ≤ ‖g‖) (q : Fin V → Fin d → ℤ) :
    gnhierPhi M m n g gb q ^ 2 ≤ (2 * ‖g‖) ^ 2 := by
  have h1 := gnhier_abs_integral_bcf (μ := M.P.toMeasure) g fun ω ↦ hierX M m n (q, ω)
  have h2 : |gnhierPhi M m n g gb q| ≤ 2 * ‖g‖ := by
    refine (abs_sub _ _).trans ?_
    linarith
  exact sq_le_sq' (by linarith [abs_le.1 h2]) (abs_le.1 h2).2

theorem gnhier_pairScale_sub (m : ℤ) (x y c : Fin d → ℝ) (a b : ℤ) :
    pairScale m (x - c) (y - c) a b = pairScale m x y a b := by
  rw [pairScale, pairScale, sub_sub_sub_cancel_right]

theorem gnhier_core [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) {R : ℝ} {γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {M : ℕ → ABKModel d} (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) {m : ℕ → ℤ} {n : ℕ → Fin V → ℤ}
    (hn : ∀ N v, n N v ≤ m N - 2)
    (hϱ : ∀ N v, molecularRatio (M N).nu (γ N) cstar (n N v + 2) ≤ R)
    {lam₂ : Fin V → Fin V → ℝ} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {𝓡 : ℕ → Set (Fin V → Vec d)} {o : Fin V} (ho : ∀ N, ∀ r ∈ 𝓡 N, r o = 0)
    (h𝓡 : ∀ N, ∀ r ∈ 𝓡 N, ∀ v w, |height (M N).nu (γ N) cstar (m N)
      (pairScale (m N) (r v) (r w) (n N v) (n N w)) - lam₂ v w| ≤ ε N)
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {G₀ : ℝ≥0 → Ω₀ → Mat d} (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    {T : MatrixChaos.RootedMetricTree V} (hTh : T.height = fun i ↦ lam₂ i i)
    (hTb : T.branchHeight = lam₂)
    {Ω₁ : Type} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Ξ : Sym2 T.V → Ω₁ → Mat d}
    (hΞ : MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀))
    (g : (Fin V → Mat d × Mat d) →ᵇ ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∀ᶠ N in atTop, ∀ r ∈ 𝓡 N, gnhierJ (m N) (n N) (fun q ↦ ENNReal.ofReal
      (gnhierPhi (M N) (m N) (n N) g (∫ ω, g (gnhierY T (fun i ↦ lam₂ i i) Ξ ω) ∂P₁) q ^ 2)) r <
        ENNReal.ofReal ε₀ := by
  classical
  set gb : ℝ := ∫ ω, g (gnhierY T (fun i ↦ lam₂ i i) Ξ ω) ∂P₁ with hgbdef
  have hgb : |gb| ≤ ‖g‖ := gnhier_abs_integral_bcf g _
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨φ, hφ, hφ'⟩ := Filter.extraction_of_frequently_atTop hcon
  push Not at hφ'
  choose r hr𝓡 hrJ using hφ'
  have hV : 1 ≤ V := Nat.succ_le_of_lt (Fin.pos o)
  let o' : Fin V := ⟨0, hV⟩
  set B : ℝ := (2 * ‖g‖) ^ 2 + 1 with hB
  have hBpos : 0 < B := by positivity
  let F : ℕ → (Fin V → Fin d → ℤ) → ℝ≥0∞ := fun k q ↦ ENNReal.ofReal
    (gnhierPhi (M (φ k)) (m (φ k)) (n (φ k)) g gb q ^ 2)
  have hF : ∀ k q, F k q ≤ ENNReal.ofReal B := fun k q ↦
    ENNReal.ofReal_le_ofReal ((gnhier_phi_bound _ _ _ g gb hgb q).trans (by linarith))
  let r' : ℕ → Fin V → Fin d → ℝ := fun k v ↦ r k v - r k o'
  have hJ' : ∀ k, ENNReal.ofReal ε₀ * volume (cube (0 : Fin d → ℝ) (m (φ k) - 2)) ≤
      ∫⁻ x, gnhierH (m (φ k)) (n (φ k)) (F k) (r' k) x := fun k ↦ by
    rw [gnhierJ_eq (ho _ _ (hr𝓡 k)) o', mul_comm]
    exact mul_le_mul' le_rfl (hrJ k)
  have hU := fun k ↦ gnhier_unif hBpos hε₀ (hF k) (r := r' k) (o := o') (sub_self _) (hJ' k)
  set μ : ℕ → Measure (Vec d) := fun k ↦ (volume (gnhierA (m (φ k)) (r' k)))⁻¹ •
    volume.restrict (gnhierA (m (φ k)) (r' k)) with hμ
  have hμprob : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦ (hU k).1
  have hdens : ∀ k, μ k ≤ ENNReal.ofReal (B / ε₀ * (3 : ℝ) ^ (-((d : ℤ) * (m (φ k) - 2)))) •
      volume.restrict (cube 0 (m (φ k) - 2)) := fun k ↦ by
    have := (hU k).2.1
    rwa [gnhier_inv_vol_cube, ← ENNReal.ofReal_mul (div_pos hBpos hε₀).le] at this
  have hlim : ∀ i j, Tendsto (fun k ↦ height (M (φ k)).nu (γ (φ k)) cstar (m (φ k))
      (pairScale (m (φ k)) (r' k i) (r' k j) (n (φ k) i) (n (φ k) j))) atTop (𝓝 (lam₂ i j)) :=
    fun i j ↦ by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k ↦ dist_nonneg) (fun k ↦ ?_)
        (hε.comp hφ.tendsto_atTop))
      rw [Real.dist_eq, gnhier_pairScale_sub]
      exact h𝓡 (φ k) (r k) (hr𝓡 k) i j
  have hmain := tendsto_cells_translated d hd cstar hcstar V hV (B / ε₀) R (fun k ↦ γ (φ k)) (fun k ↦ hγ _)
    (hγ0.comp hφ.tendsto_atTop) (fun k ↦ M (φ k)) (fun k ↦ hM _) (fun k ↦ hRot _)
    (fun k ↦ m (φ k)) (fun k i ↦ n (φ k) i) (fun k i ↦ hn _ _) (fun k i ↦ hϱ _ _) μ hμprob hdens
    r' (fun k ↦ sub_self _) (fun k i ↦ (hU k).2.2.1 i) lam₂ hlim
  obtain ⟨-, hmain⟩ := hmain
  have hkey := (hmain Ω₀ P₀ G₀ hG₀ T hTh hTb Ω₁ P₁ Ξ hΞ).2.2.2 g
  have hnn : ∀ k, ENNReal.ofReal ε₀ ≤ ENNReal.ofReal (∫ u, gnhierPhi (M (φ k)) (m (φ k)) (n (φ k)) g gb
      (fun v ↦ cellOf (n (φ k) v) (u + r' k v)) ^ 2 ∂μ k) := fun k ↦ by
    have := hμprob k
    have hmeas : Measurable fun u : Vec d ↦ gnhierPhi (M (φ k)) (m (φ k)) (n (φ k)) g gb
        (fun v ↦ cellOf (n (φ k) v) (u + r' k v)) ^ 2 :=
      (measurable_of_countable fun q ↦ gnhierPhi (M (φ k)) (m (φ k)) (n (φ k)) g gb q ^ 2).comp
        (measurable_pi_iff.2 fun v ↦ (gndesc_measurable_cellOf _).comp
          (measurable_id.add_const _))
    have hint : Integrable (fun u : Vec d ↦ gnhierPhi (M (φ k)) (m (φ k)) (n (φ k)) g gb
        (fun v ↦ cellOf (n (φ k) v) (u + r' k v)) ^ 2) (μ k) :=
      Integrable.of_bound hmeas.aestronglyMeasurable B (ae_of_all _ fun u ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (gnhier_phi_bound _ _ _ g gb hgb _).trans (by linarith))
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact (hU k).2.2.2
  obtain ⟨k, hk⟩ := (hkey.eventually (gt_mem_nhds hε₀)).exists
  exact absurd (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _) |>.1 (hnn k)) (not_le.2 hk)

end IntermittentField
