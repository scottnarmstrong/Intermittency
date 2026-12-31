module

public import AnomalousScaling.Root.Defs.Windows
public import AnomalousScaling.Prelim.Defs.Response
public import Algsuperdiff.Assumptions.ShellField.J2Observable

/-!
# Canonical errors and the bad-scale count of a window

AZ `sections/07-root.tex:42-61`: the subtracted constant matrices `H^◇_V`, the radius `r_V(K)`
and the class `𝒦_V(r)` of skew perturbations, the canonical errors `𝔈^{◇,s}_V(r)`
((e.root.canonical)), the marked scales and the count `𝒳_V` of bad scales ((e.root.count)).
The effective diffusivities `σ̄_l` enter as variables.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Root

variable {d : ℕ}

/-- `a_{c^◇_V} - H^◇_V`, where `H^◇_V = (k_{c^◇_V} - k_c)_{G_V}`; note
`k_m - k_c = a_m - a_c`. -/
@[expose] noncomputable def canonicalField (ν : ℝ) (V : Window d) (cV : ℤ) (F : Flavor)
    (ω : ℤ → ShellField d) : CoeffField d :=
  fun z ↦ coeffField ν (F.cutoff V.scale cV) ω z - volumeAverageMat V.bigCube
    (fun y ↦ coeffField ν (F.cutoff V.scale cV) ω y - coeffField ν V.scale ω y)

/-- `r_V(K) = 3^{-γc}(3^c ‖∇K‖_∞ + 3^{2c} ‖∇²K‖_∞)`, the norms taken on `N_{ρ_c+3}(V)` and
`‖∇²K‖_∞` being the Lipschitz constant of `∇K`. -/
@[expose] noncomputable def Window.radius (V : Window d) (γ : ℝ) (K : Vec d → Mat d) : ℝ≥0∞ :=
  ENNReal.ofReal ((3 : ℝ) ^ (-γ * (V.scale : ℝ))) *
    (ENNReal.ofReal ((3 : ℝ) ^ V.scale) *
        (⨆ x ∈ V.nbhd (rhoC d + 3), ENNReal.ofReal (matrixDerivativeNorm (fderiv ℝ K x))) +
      ENNReal.ofReal ((3 : ℝ) ^ (2 * V.scale)) *
        ⨆ x ∈ V.nbhd (rhoC d + 3), ⨆ y ∈ V.nbhd (rhoC d + 3),
          ENNReal.ofReal (matrixDerivativeNorm (fderiv ℝ K x - fderiv ℝ K y) / vecNorm (x - y)))

/-- `𝒦_V(r)`: the skew fields on `N_{ρ_c+3}(V)` with radius at most `r`. -/
@[expose] def Window.perturbations (V : Window d) (γ r : ℝ) : Set (Vec d → Mat d) :=
  {K | (∀ x ∈ V.nbhd (rhoC d + 3), DifferentiableAt ℝ K x) ∧
    (∀ x ∈ V.nbhd (rhoC d + 3), matTranspose (K x) = -K x) ∧ V.radius γ K ≤ ENNReal.ofReal r}

/-- The maximum over the level-`l` cubes of `𝒜^◇_V` of the supremum over `K ∈ 𝒦_V(r)` of
`𝔍(Q; a_{c^◇_V} - H^◇_V + K - (K)_{G_V}, σ̄_c)`; the empty maximum is zero. -/
@[expose] noncomputable def canonicalLevel (ν γ : ℝ) (σbar : ℤ → ℝ) (V : Window d) (cV : ℤ)
    (F : Flavor) (r : ℝ) (l : ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ⨆ x ∈ V.family F l, ⨆ K ∈ V.perturbations γ r,
    ENNReal.ofReal (coarseJ (rotCube (V.rot : Mat d) x l)
      (fun z ↦ canonicalField ν V cV F ω z + (K z - volumeAverageMat V.bigCube K))
      (σbar V.scale))

/-- **(e.root.canonical)** (`07:43-50`): the canonical error
`𝔈^{◇,s}_V(r) = ((1-3^{-2s}) Σ_{l ≤ top} 3^{-2s(c-l)} max_{Q ∈ 𝒜^◇_V(l)} sup_K 𝔍)^{1/2}`. -/
@[expose] noncomputable def canonicalError (ν γ : ℝ) (σbar : ℤ → ℝ) (V : Window d) (cV : ℤ)
    (F : Flavor) (s r : ℝ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 - (3 : ℝ) ^ (-(2 * s))) *
    ∑' n : ℕ, ENNReal.ofReal
        ((3 : ℝ) ^ (-(2 * s) * ((V.scale - (F.top V.scale - n) : ℤ) : ℝ))) *
      canonicalLevel ν γ σbar V cV F r (F.top V.scale - n) ω) ^ (1 / 2 : ℝ)

/-- The canonical errors are nondecreasing in the radius. -/
theorem canonicalError_mono_radius (ν γ : ℝ) (σbar : ℤ → ℝ) (V : Window d) (cV : ℤ) (F : Flavor)
    (s : ℝ) {r r' : ℝ} (h : r ≤ r') (ω : ℤ → ShellField d) :
    canonicalError ν γ σbar V cV F s r ω ≤ canonicalError ν γ σbar V cV F s r' ω := by
  have hsub : V.perturbations γ r ⊆ V.perturbations γ r' := fun _ hK ↦
    ⟨hK.1, hK.2.1, hK.2.2.trans (ENNReal.ofReal_le_ofReal h)⟩
  refine ENNReal.rpow_le_rpow (mul_le_mul_right (ENNReal.tsum_le_tsum fun n ↦
    mul_le_mul_right (iSup₂_mono fun x _ ↦ biSup_mono hsub) _) _) (by norm_num)

/-- `𝔈^{pl,s}_V ≤ 𝔈^{+,s}_V`. -/
theorem canonicalError_pl_le_plus (ν γ : ℝ) (σbar : ℤ → ℝ) (V : Window d) (cV : ℤ) (s r : ℝ)
    (ω : ℤ → ShellField d) :
    canonicalError ν γ σbar V cV .pl s r ω ≤ canonicalError ν γ σbar V cV .plus s r ω := by
  refine ENNReal.rpow_le_rpow (mul_le_mul_right ?_ _) (by norm_num)
  refine le_trans (ENNReal.tsum_le_tsum fun n ↦ ?_)
    (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 4) _)
  have hl : Flavor.plus.top V.scale - ((n + 4 : ℕ) : ℤ) = Flavor.pl.top V.scale - n := by
    change V.scale + 2 - ((n + 4 : ℕ) : ℤ) = V.scale - 2 - n
    push_cast
    ring
  rw [hl]
  exact mul_le_mul_right (biSup_mono (V.family_pl_subset_plus _)) _

/-! ### The count of bad scales -/

/-- Marked scales: distinct elements of `𝒯` differ by at least `h`. -/
@[expose] def IsMarkedScales (h : ℕ) (T : Finset ℤ) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, s ≠ t → (h : ℤ) ≤ |s - t|

/-- `ε_i = ε_0 (1 + Σ_{l ∈ 𝒯, i+h ≤ l ≤ c} 3^{-(l-i)/8})`. -/
@[expose] noncomputable def countThreshold (ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (c i : ℤ) : ℝ :=
  ε₀ * (1 + ∑ l ∈ T.filter (fun l ↦ i + h ≤ l ∧ l ≤ c), (3 : ℝ) ^ (-((l - i : ℤ) : ℝ) / 8))

/-- **(e.root.count)** (`07:52-60`): the count
`𝒳_V = sup_{l ≤ c} max_z (Σ_{i=l}^c 1{e_i(z; c_V) > ε_i} - δ_cnt (c-l+1))_+` over
`z ∈ 3^{l-1}ℤ^d ∩ R^t N_{ρ_c}(V)`. -/
@[expose] noncomputable def windowCount [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ) (δcnt ε₀ : ℝ) (h : ℕ)
    (T : Finset ℤ) (V : Window d) (cV : ℤ) (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  badScaleCount ν σbar T (V.rot : Mat d) ω V.scale cV
    (matVecMul (V.rot : Mat d) ⁻¹' V.nbhd (rhoC d)) δcnt (countThreshold ε₀ h T V.scale)

/-- The count depends on `𝒯` only through `𝒯 ∩ (-∞, c]`. -/
theorem windowCount_filter [NeZero d] (ν : ℝ) (σbar : ℤ → ℝ) (δcnt ε₀ : ℝ) (h : ℕ)
    (T : Finset ℤ) (V : Window d) (cV : ℤ) (ω : ℤ → ShellField d) :
    windowCount ν σbar δcnt ε₀ h (T.filter (· ≤ V.scale)) V cV ω =
      windowCount ν σbar δcnt ε₀ h T V cV ω := by
  have hpath : ∀ (x : Vec d) (i : ℤ), i ≤ V.scale →
      pathCentre (T.filter (· ≤ V.scale)) i x = pathCentre T i x := fun x i hi ↦ by
    have : (T.filter (· ≤ V.scale)).filter (fun t ↦ t + 2 ≤ i) =
        T.filter (fun t ↦ t + 2 ≤ i) := by
      rw [Finset.filter_filter]
      exact Finset.filter_congr fun t _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨by lia, h⟩⟩
    unfold pathCentre
    rw [this]
  have hthr : countThreshold ε₀ h (T.filter (· ≤ V.scale)) V.scale =
      countThreshold ε₀ h T V.scale := funext fun i ↦ by
    unfold countThreshold
    rw [Finset.filter_filter]
    refine congrArg (fun S ↦ ε₀ * (1 + ∑ l ∈ S, (3 : ℝ) ^ (-((l - i : ℤ) : ℝ) / 8)))
      (Finset.filter_congr fun t _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.2, h⟩⟩)
  unfold windowCount badScaleCount
  rw [hthr]
  refine iSup_congr fun l₀ ↦ iSup_congr fun _ ↦ iSup_congr fun z ↦ iSup_congr fun _ ↦ ?_
  refine congrArg ENNReal.ofReal (congrArg₂ (· - ·)
    (congrArg (fun n : ℕ ↦ (n : ℝ)) (congrArg Finset.card ?_)) rfl)
  refine Finset.filter_congr fun i hi ↦ ?_
  unfold pathError
  rw [hpath _ i (Finset.mem_Icc.1 hi).2]

/-- Since `h ≥ 8` and the marked scales are `h`-separated, `ε_0 ≤ ε_i ≤ 2 ε_0`. -/
theorem countThreshold_bounds {ε₀ : ℝ} (hε : 0 ≤ ε₀) {h : ℕ} (hh : 8 ≤ h) {T : Finset ℤ}
    (hT : IsMarkedScales h T) (c i : ℤ) :
    ε₀ ≤ countThreshold ε₀ h T c i ∧ countThreshold ε₀ h T c i ≤ 2 * ε₀ := by
  set S := T.filter (fun l ↦ i + h ≤ l ∧ l ≤ c) with hS
  set f : ℤ → ℝ := fun l ↦ (3 : ℝ) ^ (-((l - i : ℤ) : ℝ) / 8) with hf
  have h0 : 0 ≤ ∑ l ∈ S, f l := Finset.sum_nonneg fun l _ ↦ by positivity
  -- one term for each block of length `h`
  set g : ℤ → ℕ := fun l ↦ ((l - i) / h).toNat with hg
  set q : ℝ := (3 : ℝ) ^ (-(1 : ℝ)) with hq
  have hh0 : (0 : ℤ) < h := by lia
  have hblock : ∀ l ∈ S, 1 ≤ (l - i) / (h : ℤ) := fun l hl ↦ by
    have := (Finset.mem_filter.1 hl).2.1
    exact (Int.le_ediv_iff_mul_le hh0).2 (by lia)
  have hinj : Set.InjOn g S := by
    intro a ha b hb hab
    by_contra hne
    have ha1 := hblock a ha
    have hb1 := hblock b hb
    have heq : (a - i) / (h : ℤ) = (b - i) / (h : ℤ) := by
      simp only [hg] at hab
      lia
    have hsep := hT a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hne
    have e1 := Int.mul_ediv_add_emod (a - i) h
    have e2 := Int.mul_ediv_add_emod (b - i) h
    rw [heq] at e1
    have m1 := Int.emod_nonneg (a - i) hh0.ne'
    have m2 := Int.emod_nonneg (b - i) hh0.ne'
    have m3 := Int.emod_lt_of_pos (a - i) hh0
    have m4 := Int.emod_lt_of_pos (b - i) hh0
    have : |a - b| < (h : ℤ) := abs_lt.2 ⟨by lia, by lia⟩
    exact absurd hsep (not_le.2 this)
  have hfg : ∀ l ∈ S, f l ≤ q ^ g l := fun l hl ↦ by
    have h1 := hblock l hl
    have h8 : (8 : ℤ) * g l ≤ l - i := by
      have h2 : ((g l : ℕ) : ℤ) = (l - i) / h := Int.toNat_of_nonneg (zero_le_one.trans h1)
      have h3 := Int.ediv_mul_le (l - i) hh0.ne'
      have h4 : (8 : ℤ) * ((l - i) / h) ≤ (l - i) / h * h := by
        rw [mul_comm ((l - i) / (h : ℤ))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (zero_le_one.trans h1)
      rw [h2]
      exact h4.trans h3
    have h8' : (8 : ℝ) * (g l : ℝ) ≤ ((l - i : ℤ) : ℝ) := by exact_mod_cast h8
    rw [hf, hq, ← Real.rpow_natCast _ (g l), ← Real.rpow_mul zero_le_three]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h8'])
  have hq0 : 0 ≤ q := Real.rpow_nonneg zero_le_three _
  have hq3 : q = 1 / 3 := by rw [hq, Real.rpow_neg_one, one_div]
  have h1 : ∑ l ∈ S, f l ≤ 1 := by
    have hle : ∑ l ∈ S, f l ≤ ∑ n ∈ S.image g, q ^ n := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_le_sum hfg
    have hsub : S.image g ⊆ (Finset.range ((S.image g).sup id + 1)).erase 0 := fun n hn ↦ by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_range.2 (Nat.lt_succ_of_le
        (Finset.le_sup (f := id) hn))⟩
      have := hblock l hl
      simp only [hg]
      lia
    refine hle.trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun n _ _ ↦ pow_nonneg hq0 n).trans ?_)
    set N := (S.image g).sup id with hN
    have hsum : ∑ n ∈ (Finset.range (N + 1)).erase 0, q ^ n =
        (∑ n ∈ Finset.range (N + 1), q ^ n) - 1 := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_range.2 (Nat.succ_pos N)), pow_zero]
    have hgeo : ∑ n ∈ Finset.range (N + 1), q ^ n ≤ 3 / 2 := by
      rw [hq3, geom_sum_eq (by norm_num)]
      have : (0 : ℝ) ≤ (1 / 3) ^ (N + 1) := by positivity
      rw [div_le_iff_of_neg (by norm_num)]
      linarith only [this]
    exact hsum.trans_le ((sub_le_sub_right hgeo 1).trans (by norm_num))
  have hdef : countThreshold ε₀ h T c i = ε₀ * (1 + ∑ l ∈ S, f l) := rfl
  rw [hdef]
  constructor
  · exact le_mul_of_one_le_right hε (le_add_of_nonneg_right h0)
  · rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith only [h1]) hε

end AnomalousScaling.Root
