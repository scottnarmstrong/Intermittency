module

public import LagrangianIntermittency.Floor.Face.Limit
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The face formula (`sections/06-floor.tex:30-33`, (e.floor.face))

For `u` continuous on an open `V ⊇ closure (y + □_n)` with weak derivative `g` in the direction `eᵢ`:
`3^n ∫_{Q} ∂ᵢu = ∫_{Q} (u(x̂ + 3^n eᵢ) - u(x̂)) dx`, where `x̂` is `x` with its `i`-th coordinate
replaced by `yᵢ - 3^n/2`. Since the integrand does not depend on `xᵢ`, this is the average over the
face `F_i` of the increments of `u` across the cell. -/

public section

open MeasureTheory Set Metric Homogenization Filter Topology

namespace LagrangianIntermittency

variable {d : ℕ} {y : Vec d} {r : ℝ} {i : Fin d}

private theorem liface_integral_split {n : ℕ} (i : Fin (n + 1)) (β : ℝ → ℝ)
    (Ψ : (Fin (n + 1) → ℝ) → ℝ) (hΨ : ∀ x s, Ψ (Function.update x i s) = Ψ x) :
    ∫ x : Fin (n + 1) → ℝ, β (x i) * Ψ x =
      (∫ s, β s) * ∫ x' : Fin n → ℝ, Ψ (Fin.insertNth i 0 x') := by
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have h := hmp.integral_comp' (g := fun p : ℝ × (Fin n → ℝ) ↦ β p.1 * Ψ (Fin.insertNth i 0 p.2))
  have h2 : ∀ x : Fin (n + 1) → ℝ, β (x i) * Ψ x =
      (fun p : ℝ × (Fin n → ℝ) ↦ β p.1 * Ψ (Fin.insertNth i 0 p.2))
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i x) := fun x ↦ by
    show β (x i) * Ψ x = β (x i) * Ψ (Fin.insertNth i 0 (fun j ↦ x (i.succAbove j)))
    rw [show Fin.insertNth i 0 (fun j ↦ x (i.succAbove j)) = Function.update x i 0 from by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp, hΨ]
  simp_rw [h2]
  rw [h]
  exact integral_prod_mul (μ := volume) (ν := volume) β (fun x' ↦ Ψ (Fin.insertNth i 0 x'))

/-- Integrals against a function of one coordinate, of a function independent of it, are
proportional to the integral of the coordinate function. -/
theorem liface_integral_indep {β₁ β₂ : ℝ → ℝ} {Ψ : Vec d → ℝ}
    (hΨ : ∀ x s, Ψ (Function.update x i s) = Ψ x) :
    (∫ s, β₂ s) * ∫ x, β₁ (x i) * Ψ x = (∫ s, β₁ s) * ∫ x, β₂ (x i) * Ψ x := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := i.pos; omega⟩
  rw [liface_integral_split i β₁ Ψ hΨ, liface_integral_split i β₂ Ψ hΨ]
  ring

private theorem liface_chi_update (x : Vec d) (s : ℝ) (r δ : ℝ) :
    lifaceChi y r δ i (Function.update x i s) = lifaceChi y r δ i x :=
  Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private theorem liface_chi_le_one (hr : 0 ≤ r) {δ : ℝ} (hδ : 0 < δ) (x : Vec d) :
    lifaceChi y r δ i x ≤ 1 :=
  Finset.prod_le_one₀ (fun k _ ↦ lifaceBump_nonneg hδ (by linarith) _) fun k _ ↦
    lifaceBump_le_one _

private theorem liface_chi_of_mem {r δ : ℝ} (hδ : 0 < δ) {x : Vec d}
    (h : ∀ k, k ≠ i → x k ∈ Icc (y k - r) (y k + r)) : lifaceChi y r δ i x = 1 :=
  Finset.prod_eq_one fun k hk ↦ lifaceBump_of_mem hδ (h k (Finset.ne_of_mem_erase hk)).1
    (h k (Finset.ne_of_mem_erase hk)).2

private theorem liface_chi_support {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) {x : Vec d}
    (h : lifaceChi y r δ i x ≠ 0) (k : Fin d) (hk : k ≠ i) :
    x k ∈ Icc (y k - r - δ) (y k + r + δ) := by
  by_contra h'
  exact h (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
    (lifaceBump_of_notMem hδ (by linarith) (by simpa [sub_sub] using h')))

/-- Two-sided integration of a function independent of `xᵢ` against `W` and against the indicator of
`[yᵢ - r, yᵢ + r]` in `xᵢ`. -/
private theorem liface_indep_W {F : Vec d → ℝ} (hF : ∀ x s, F (Function.update x i s) = F x)
    (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) :
    (2 * r) * ∫ x, F x * lifaceW y r δ i x =
      ∫ x, (Icc (y i - r) (y i + r)).indicator (fun _ ↦ (1 : ℝ)) (x i) *
        (F x * lifaceChi y r δ i x) := by
  have h := liface_integral_indep (i := i) (β₁ := lifaceDens (y i - r - δ) δ)
    (β₂ := (Icc (y i - r) (y i + r)).indicator fun _ ↦ (1 : ℝ))
    (Ψ := fun x ↦ F x * lifaceChi y r δ i x) fun x s ↦ by rw [hF, liface_chi_update]
  rw [integral_lifaceDens hδ, integral_indicator measurableSet_Icc, setIntegral_const] at h
  simp only [Real.volume_real_Icc, smul_eq_mul, mul_one, one_mul] at h
  rw [max_eq_left (by linarith)] at h
  have h2 : ∫ x, F x * lifaceW y r δ i x =
      ∫ x, lifaceDens (y i - r - δ) δ (x i) * (F x * lifaceChi y r δ i x) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp only [lifaceW]; ring)
  rw [h2, ← h]
  ring_nf

/-- The increment of `u` across the cell in direction `eᵢ`, as a function of the other coordinates:
`u(x̂ + (2r) eᵢ) - u(x̂)` with `x̂ = update x i (yᵢ - r)`. -/
@[expose] noncomputable def lifaceFaceDiff (u : Vec d → ℝ) (y : Vec d) (r : ℝ) (i : Fin d)
    (x : Vec d) : ℝ :=
  u (Function.update x i (y i + r)) - u (Function.update x i (y i - r))

private theorem liface_update_mem {ρ s : ℝ} {x : Vec d} (hx : x ∈ closedBall y ρ)
    (hs : |s - y i| ≤ ρ) : Function.update x i s ∈ closedBall y ρ := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hs
  rw [mem_closedBall, dist_pi_le_iff hρ] at hx ⊢
  intro k
  by_cases hk : k = i
  · subst hk
    simpa [Real.dist_eq] using hs
  · simpa [Function.update_of_ne hk] using hx k

private theorem liface_faceDiff_continuousOn {V : Set (Vec d)} {u : Vec d → ℝ}
    (hc : ContinuousOn u V) {ρ : ℝ} (hr : 0 ≤ r) (hρ : r ≤ ρ) (hV : closedBall y ρ ⊆ V) :
    ContinuousOn (lifaceFaceDiff u y r i) (closedBall y ρ) := by
  have hmem : ∀ s, |s - y i| ≤ r → MapsTo (fun x : Vec d ↦ Function.update x i s)
      (closedBall y ρ) (closedBall y ρ) := fun s hs x hx ↦
    liface_update_mem hx (hs.trans hρ)
  refine ContinuousOn.sub ?_ ?_
  · exact (hc.mono hV).comp (continuous_id.update i continuous_const).continuousOn
      (hmem _ (by simp [abs_of_nonneg hr]))
  · exact (hc.mono hV).comp (continuous_id.update i continuous_const).continuousOn
      (hmem _ (by simp [abs_of_nonneg hr]))

private theorem liface_faceDiff_W_integrable {V : Set (Vec d)} {u : Vec d → ℝ}
    (hc : ContinuousOn u V) (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) (hV : closedBall y (r + δ) ⊆ V) :
    Integrable fun x ↦ lifaceFaceDiff u y r i x * lifaceW y r δ i x := by
  have hcont : ContinuousOn (fun x ↦ lifaceFaceDiff u y r i x * lifaceW y r δ i x)
      (closedBall y (r + δ)) :=
    (liface_faceDiff_continuousOn hc hr.le (by linarith) hV).mul liface_W_cont.continuousOn
  refine (integrableOn_iff_integrable_of_support_subset (s := closedBall y (r + δ)) ?_).1
    (hcont.integrableOn_compact (isCompact_closedBall _ _))
  intro x hx
  exact liface_W_support (i := i) hr.le hδ (Or.inl fun h ↦ hx (by simp only [h, mul_zero]))

private theorem liface_shiftBox_mem {δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) {x : Vec d}
    (hxi : x i ∈ Icc (y i - r - δ) (y i - r)) (hx : x ∈ closedBall y (r + δ)) :
    x + (2 * r + δ) • basisVec i ∈ closedBall y (r + δ) ∧
      dist (x + (2 * r + δ) • basisVec i) (Function.update x i (y i + r)) ≤ δ := by
  have hρ : 0 ≤ r + δ := by linarith
  have hx' := (dist_pi_le_iff hρ).1 (mem_closedBall.1 hx)
  constructor
  · rw [mem_closedBall, dist_pi_le_iff hρ]
    intro k
    by_cases hk : k = i
    · subst hk
      simp only [basisVec, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        Real.dist_eq, abs_le]
      constructor <;> linarith [hxi.1, hxi.2]
    · simpa [basisVec, Pi.single_apply, hk] using hx' k
  · have hδ' : 0 ≤ δ := hδ.le
    rw [dist_pi_le_iff hδ']
    intro k
    by_cases hk : k = i
    · subst hk
      simp only [basisVec, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
        Function.update_self, Real.dist_eq, abs_le]
      constructor <;> linarith [hxi.1, hxi.2]
    · simp [basisVec, hk, hδ']

private theorem liface_update_dist {δ : ℝ} (hδ : 0 < δ) {x : Vec d}
    (hxi : x i ∈ Icc (y i - r - δ) (y i - r)) :
    dist x (Function.update x i (y i - r)) ≤ δ := by
  rw [dist_pi_le_iff hδ.le]
  intro k
  by_cases hk : k = i
  · subst hk
    simp only [Function.update_self, Real.dist_eq, abs_le]
    constructor <;> linarith [hxi.1, hxi.2]
  · simp [Function.update_of_ne hk, hδ.le]

/-- Step A: replacing the shifted increment by the face increment costs `o(1)` as `δ → 0`. -/
private theorem liface_err {V : Set (Vec d)} {u : Vec d → ℝ} {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hr : 0 < r) (hK : closedBall y (r + δ0) ⊆ V) (hc : ContinuousOn u V) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ δ, 0 < δ → δ < η → δ ≤ δ0 →
      |(∫ x, (u (x + (2 * r + δ) • basisVec i) - u x) * lifaceW y r δ i x) -
        ∫ x, lifaceFaceDiff u y r i x * lifaceW y r δ i x| ≤ ε := by
  have huc := (isCompact_closedBall y (r + δ0)).uniformContinuousOn_of_continuous (hc.mono hK)
  have hC : 0 < (2 * r + 2 * δ0) ^ (d - 1) := by positivity
  obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuousOn_iff.1 huc
    (ε / (2 * (2 * r + 2 * δ0) ^ (d - 1))) (by positivity)
  refine ⟨η, hη, fun δ hδ hδη hδδ0 ↦ ?_⟩
  have hKδ : closedBall y (r + δ) ⊆ closedBall y (r + δ0) :=
    closedBall_subset_closedBall (by linarith)
  have h1 := liface_DW_integrable (i := i) (y := y) (r := r) (δ := δ)
    ((hc.mono hK).integrableOn_compact (isCompact_closedBall _ _)) hr.le hδ hKδ
  have h2 := liface_faceDiff_W_integrable (i := i) (y := y) hc hr hδ (hKδ.trans hK)
  have hW := liface_W_integrable (i := i) (y := y) hr.le hδ
  rw [← integral_sub h1 h2]
  set C := (2 * r + 2 * δ0) ^ (d - 1) with hCdef
  have hWC : ∫ x, lifaceW y r δ i x ≤ C := (liface_integral_W hr.le hδ).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _)
  have hb := norm_integral_le_of_norm_le (hW.const_mul (ε / C))
    (f := fun x ↦ (u (x + (2 * r + δ) • basisVec i) - u x) * lifaceW y r δ i x -
      lifaceFaceDiff u y r i x * lifaceW y r δ i x)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_eq_abs] at hb
    refine hb.trans ?_
    rw [integral_const_mul]
    calc ε / C * ∫ x, lifaceW y r δ i x ≤ ε / C * C :=
          mul_le_mul_of_nonneg_left hWC (by positivity)
      _ = ε := by field_simp
  · by_cases hx : lifaceW y r δ i x = 0
    · simp [hx]
    · have hxS := liface_W_support (i := i) hr.le hδ (Or.inl hx)
      have hxi := liface_W_mem_Icc hδ hx
      obtain ⟨hp1, hd1⟩ := liface_shiftBox_mem hr.le hδ hxi hxS
      have hd2 := liface_update_dist hδ hxi
      have hq1 : Function.update x i (y i + r) ∈ closedBall y (r + δ0) :=
        liface_update_mem (hKδ hxS) (by
          rw [add_sub_cancel_left, abs_of_nonneg hr.le]
          linarith)
      have hq2 : Function.update x i (y i - r) ∈ closedBall y (r + δ0) :=
        liface_update_mem (hKδ hxS) (by
          rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hr.le]
          linarith)
      have e1 := hη' _ (hKδ hp1) _ hq1 (hd1.trans_lt hδη)
      have e2 := hη' _ (hKδ hxS) _ hq2 (hd2.trans_lt hδη)
      rw [Real.dist_eq] at e1 e2
      have hWn : 0 ≤ lifaceW y r δ i x := liface_W_nonneg hr.le hδ x
      have hsum : |(u (x + (2 * r + δ) • basisVec i) - u x) - lifaceFaceDiff u y r i x| <
          ε / C := by
        have : (u (x + (2 * r + δ) • basisVec i) - u x) - lifaceFaceDiff u y r i x =
            (u (x + (2 * r + δ) • basisVec i) - u (Function.update x i (y i + r))) -
              (u x - u (Function.update x i (y i - r))) := by
          simp only [lifaceFaceDiff]; ring
        rw [this]
        calc _ ≤ |u (x + (2 * r + δ) • basisVec i) - u (Function.update x i (y i + r))| +
              |u x - u (Function.update x i (y i - r))| := abs_sub _ _
          _ < ε / (2 * C) + ε / (2 * C) := add_lt_add e1 e2
          _ = ε / C := by field_simp; ring
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hWn]
      exact mul_le_mul_of_nonneg_right hsum.le hWn

/-- The integrand `θ_δ = 1_{[yᵢ-r, yᵢ+r]}(xᵢ) · F(x) · χ_δ(x)` of step B. -/
private noncomputable def lifaceTheta (u : Vec d → ℝ) (y : Vec d) (r δ : ℝ) (i : Fin d)
    (x : Vec d) : ℝ :=
  (Icc (y i - r) (y i + r)).indicator (fun _ ↦ (1 : ℝ)) (x i) *
    (lifaceFaceDiff u y r i x * lifaceChi y r δ i x)

private theorem liface_theta_supp {u : Vec d → ℝ} {δ δ0 : ℝ} (hδ : 0 < δ) (hδ0 : δ ≤ δ0)
    (hr : 0 < r) {x : Vec d} (hx : lifaceTheta u y r δ i x ≠ 0) :
    x ∈ closedBall y (r + δ0) := by
  have hρ : 0 ≤ r + δ0 := by linarith
  have h1 : x i ∈ Icc (y i - r) (y i + r) := by
    by_contra h
    exact hx (by simp [lifaceTheta, h])
  have h2 : lifaceChi y r δ i x ≠ 0 := fun h ↦ hx (by simp [lifaceTheta, h])
  refine liface_mem_ball_of_ne hρ fun k ↦ ?_
  by_cases hk : k = i
  · subst hk
    constructor <;> linarith [h1.1, h1.2]
  · have := liface_chi_support hr.le hδ h2 k hk
    constructor <;> linarith [this.1, this.2]

private theorem liface_tendsto_theta_pt {u : Vec d → ℝ} {δj : ℕ → ℝ} (hpos : ∀ j, 0 < δj j)
    (hlim : Tendsto δj atTop (𝓝 0)) (hr : 0 < r) (x : Vec d) :
    Tendsto (fun j ↦ lifaceTheta u y r (δj j) i x) atTop
      (𝓝 ((closedBall y r).indicator (lifaceFaceDiff u y r i) x)) := by
  by_cases hx : x ∈ closedBall y r
  · have hmem : ∀ k, x k ∈ Icc (y k - r) (y k + r) := fun k ↦ by
      have := (dist_pi_le_iff hr.le).1 (mem_closedBall.1 hx) k
      rw [Real.dist_eq, abs_le] at this
      constructor <;> linarith [this.1, this.2]
    rw [indicator_of_mem hx]
    refine tendsto_const_nhds.congr fun j ↦ ?_
    simp [lifaceTheta, indicator_of_mem (hmem i), liface_chi_of_mem (hpos j) fun k _ ↦ hmem k]
  · rw [indicator_of_notMem hx]
    obtain ⟨k, hk⟩ : ∃ k, x k ∉ Icc (y k - r) (y k + r) := by
      by_contra h
      push Not at h
      exact hx (mem_closedBall.2 ((dist_pi_le_iff hr.le).2 fun k ↦ by
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(h k).1, (h k).2]))
    by_cases hki : k = i
    · subst hki
      refine tendsto_const_nhds.congr fun j ↦ ?_
      simp [lifaceTheta, indicator_of_notMem hk]
    · obtain ⟨gap, hgap, hg⟩ : ∃ gap > 0, ∀ δ, δ < gap → x k ∉ Icc (y k - r - δ) (y k + r + δ) := by
        simp only [mem_Icc, not_and_or, not_le] at hk
        rcases hk with hk | hk
        · exact ⟨y k - r - x k, by linarith, fun δ hδ h ↦ by linarith [h.1]⟩
        · exact ⟨x k - y k - r, by linarith, fun δ hδ h ↦ by linarith [h.2]⟩
      have hev : ∀ᶠ j in atTop, δj j < gap := hlim.eventually (gt_mem_nhds hgap)
      refine tendsto_const_nhds.congr' (hev.mono fun j hj ↦ ?_)
      have : lifaceChi y r (δj j) i x = 0 := by
        by_contra h
        exact hg _ hj (liface_chi_support hr.le (hpos j) h k hki)
      simp [lifaceTheta, this]

/-- Step C: `∫ θ_{δⱼ} → ∫_{closedBall y r} F` by dominated convergence. -/
private theorem liface_tendsto_theta {V : Set (Vec d)} {u : Vec d → ℝ} {δ0 : ℝ} (hδ0 : 0 < δ0)
    (hr : 0 < r) (hK : closedBall y (r + δ0) ⊆ V) (hc : ContinuousOn u V) {δj : ℕ → ℝ}
    (hpos : ∀ j, 0 < δj j) (hle : ∀ j, δj j ≤ δ0) (hlim : Tendsto δj atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x, lifaceTheta u y r (δj j) i x) atTop
      (𝓝 (∫ x in closedBall y r, lifaceFaceDiff u y r i x)) := by
  have hFc := liface_faceDiff_continuousOn (i := i) hc hr.le (ρ := r + δ0) (by linarith) hK
  obtain ⟨B, hB⟩ := (isCompact_closedBall y (r + δ0)).exists_bound_of_continuousOn hFc
  rw [← integral_indicator measurableSet_closedBall]
  refine tendsto_integral_of_dominated_convergence
    ((closedBall y (r + δ0)).indicator fun _ ↦ B) (fun j ↦ ?_) ?_ (fun j ↦ ?_)
    (Filter.Eventually.of_forall fun x ↦ liface_tendsto_theta_pt hpos hlim hr x)
  · have hS : MeasurableSet (closedBall y (r + δ0)) := measurableSet_closedBall
    have hzero : lifaceTheta u y r (δj j) i = (closedBall y (r + δ0)).indicator
        (lifaceTheta u y r (δj j) i) := by
      funext x
      by_cases hx : x ∈ closedBall y (r + δ0)
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        by_contra h
        exact hx (liface_theta_supp (hpos j) (hle j) hr h)
    rw [hzero, aestronglyMeasurable_indicator_iff hS]
    refine AEStronglyMeasurable.mul ?_ ?_
    · exact (measurable_const.indicator measurableSet_Icc |>.comp (measurable_pi_apply i)
        |>.aestronglyMeasurable)
    · exact (hFc.mul liface_chi_cont.continuousOn).aestronglyMeasurable hS
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top.ne))
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ closedBall y (r + δ0)
    · rw [indicator_of_mem hx, lifaceTheta, norm_mul, norm_mul]
      have hi : ‖(Icc (y i - r) (y i + r)).indicator (fun _ ↦ (1 : ℝ)) (x i)‖ ≤ 1 := by
        unfold indicator
        split_ifs <;> simp
      have hχ : ‖lifaceChi y r (δj j) i x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (liface_chi_nonneg hr.le (hpos j) x)]
        exact liface_chi_le_one hr.le (hpos j) x
      have hF := hB x hx
      have hB0 : 0 ≤ B := (norm_nonneg _).trans hF
      calc _ ≤ 1 * (B * 1) := by gcongr
        _ = B := by ring
    · rw [indicator_of_notMem hx]
      have : lifaceTheta u y r (δj j) i x = 0 := by
        by_contra h
        exact hx (liface_theta_supp (hpos j) (hle j) hr h)
      simp [this]

/-- **The face formula** (`sections/06-floor.tex:30-33`, (e.floor.face)). If `u ∈ H¹_loc(V)` is
continuous on the open set `V ⊇ closedBall y r` with weak derivative `g = ∂ᵢu`, then
`2r ∫_{B(y,r)} ∂ᵢu = ∫_{B(y,r)} (u(x̂ + 2r eᵢ) - u(x̂)) dx`, where `x̂ = update x i (yᵢ - r)`; the
right side is written with `lifaceFaceDiff`, i.e. `u(update x i (yᵢ + r)) - u(update x i (yᵢ - r))`. -/
theorem liface_face_formula {V : Set (Vec d)} (hV : IsOpen V) {u g : Vec d → ℝ} {i : Fin d}
    (hw : HasWeakPartialDerivOn V i u g) (hg : IntegrableOn g V) (hu : IntegrableOn u V)
    (hc : ContinuousOn u V) (hr : 0 < r) (hQ : closedBall y r ⊆ V) :
    (2 * r) * ∫ x in ball y r, g x = ∫ x in ball y r, lifaceFaceDiff u y r i x := by
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨δ0, hδ0, hK, δj, hpos, hle, hlim⟩ := liface_exists_seq hV hr hQ
  have hT := liface_tendsto_cube hg hr hQ hpos hlim
  have hΘ := liface_tendsto_theta (i := i) hδ0 hr hK hc hpos hle hlim
  have hKj : ∀ j, closedBall y (r + δj j) ⊆ V := fun j ↦
    (closedBall_subset_closedBall (by linarith [hle j])).trans hK
  -- the weak identity gives `∫ g φ_j = E_j`
  have hE : ∀ j, ∫ x in V, g x * lifaceTest y r (δj j) x =
      ∫ x, (u (x + (2 * r + δj j) • basisVec i) - u x) * lifaceW y r (δj j) i x := fun j ↦
    liface_weak_identity hw hu hr.le (hpos j) (hKj j)
  -- step B: `2r ∫ F W_j = ∫ θ_j`
  have hB : ∀ j, (2 * r) * ∫ x, lifaceFaceDiff u y r i x * lifaceW y r (δj j) i x =
      ∫ x, lifaceTheta u y r (δj j) i x := fun j ↦ by
    have := liface_indep_W (i := i) (y := y) (F := lifaceFaceDiff u y r i)
      (fun x s ↦ by simp [lifaceFaceDiff, Function.update_idem]) hr (hpos j)
    rw [this]
    rfl
  -- step A: `E_j - A_j → 0`
  have hA : Tendsto (fun j ↦ (∫ x, (u (x + (2 * r + δj j) • basisVec i) - u x) *
        lifaceW y r (δj j) i x) - ∫ x, lifaceFaceDiff u y r i x * lifaceW y r (δj j) i x)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨η, hη, h⟩ := liface_err (i := i) hδ0 hr hK hc (half_pos hε)
    filter_upwards [hlim.eventually (gt_mem_nhds hη)] with j hj
    rw [Real.dist_eq, sub_zero]
    exact (h _ (hpos j) hj (hle j)).trans_lt (half_lt_self hε)
  have hlim2 : Tendsto (fun j ↦ (2 * r) * ∫ x in V, g x * lifaceTest y r (δj j) x) atTop
      (𝓝 (∫ x in closedBall y r, lifaceFaceDiff u y r i x)) := by
    have h3 := (hA.const_mul (2 * r)).add hΘ
    rw [mul_zero, zero_add] at h3
    refine h3.congr fun j ↦ ?_
    rw [hE j, mul_sub, hB j]
    ring
  have heq := tendsto_nhds_unique (hT.const_mul (2 * r)) hlim2
  rw [heq]
  exact (setIntegral_congr_set (liface_ball_ae_eq_closedBall y r)).symm

end LagrangianIntermittency
