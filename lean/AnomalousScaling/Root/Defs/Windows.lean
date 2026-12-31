module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Prelim.Defs.Paths
public import AnomalousScaling.Prelim.Defs.Rotation

/-!
# Windows

AZ `sections/07-root.tex:36-41,92`: the windows `V = (R, y, c)` with their window cube `W_V`,
neighbourhoods `N_a(V)`, large cube `G_V`, the three cube families `𝒜^pl_V`, `𝒜^+_V`,
`𝒜^cor_V` and the σ-algebras `𝒰_V`, `ℒ_V`; the containments of `07:92`.
Cubes are given in pulled-back coordinates: the centre `x` at level `l` stands for the cube
`R(x + □_l)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Pointwise

namespace AnomalousScaling.Root

variable {d : ℕ}

/-- `c_G = ⌈log₃(2 + 8√d)⌉`. -/
@[expose] noncomputable def cG (d : ℕ) : ℕ := ⌈Real.logb 3 (2 + 8 * Real.sqrt d)⌉₊

/-- `ρ₂ = 3^{c_G} + 6`. -/
@[expose] noncomputable def rho2 (d : ℕ) : ℝ := (3 : ℝ) ^ cG d + 6

/-- `ρ_c = ρ₂ + 10`. -/
@[expose] noncomputable def rhoC (d : ℕ) : ℝ := rho2 d + 10

/-- A window `V = (R, y, c)`: a rotation `R ∈ O(d)`, a centre `y ∈ 3^{c-2}ℤ^d` and a scale `c`. -/
structure Window (d : ℕ) where
  /-- The rotation `R`. -/
  rot : Matrix.orthogonalGroup (Fin d) ℝ
  /-- The centre `y`, in pulled-back coordinates. -/
  centre : Vec d
  /-- The scale `c`. -/
  scale : ℤ
  centre_mem : ∃ z : Fin d → ℤ, centre = (3 : ℝ) ^ (scale - 2) • fun i ↦ (z i : ℝ)

/-- The three flavors `◇ ∈ {pl, +, cor}`. -/
inductive Flavor
  | pl
  | plus
  | cor
  deriving DecidableEq

/-- The top scale of the family `𝒜^◇_V`: `c - 2`, `c + 2` and `c`. -/
@[expose] def Flavor.top : Flavor → ℤ → ℤ
  | .pl, c => c - 2
  | .plus, c => c + 2
  | .cor, c => c

/-- The cutoff scale `c^◇_V`: `c_V` for `pl` and `+`, and `c` for `cor`. -/
@[expose] def Flavor.cutoff : Flavor → ℤ → ℤ → ℤ
  | .pl, _, cV => cV
  | .plus, _, cV => cV
  | .cor, c, _ => c

instance : Countable Flavor :=
  (show Function.Injective fun F : Flavor ↦ F.top 0 by
    intro a b h
    cases a <;> cases b <;> simp_all [Flavor.top]).countable

namespace Window

/-- The window cube `W_V = R(y + □_c)`. -/
@[expose] def carrier (V : Window d) : Set (Vec d) := rotCube (V.rot : Mat d) V.centre V.scale

/-- `N_a(V)`: the points at distance less than `a √d 3^c` from `W_V`. -/
@[expose] def nbhd (V : Window d) (a : ℝ) : Set (Vec d) :=
  {x | ∃ w ∈ V.carrier, vecNorm (x - w) < a * Real.sqrt d * (3 : ℝ) ^ V.scale}

/-- `G_V = R(y + □_{c + c_G})`. -/
@[expose] def bigCube (V : Window d) : Set (Vec d) :=
  rotCube (V.rot : Mat d) V.centre (V.scale + cG d)

/-- A cube is near `V` if it meets `N_{ρ₂}(V)`. -/
@[expose] def IsNear (V : Window d) (Q : Set (Vec d)) : Prop := (Q ∩ V.nbhd (rho2 d)).Nonempty

/-- The centres of the level-`l` cubes of the family `𝒜^◇_V`: for `pl` and `+` the triadic
cubes contained in a triadic cube near `V` of scale `c - 2`, respectively `c + 2`; for `cor`
the cubes of `𝒬_l(W_V)`, `l ≤ c`. -/
@[expose] def family (V : Window d) : Flavor → ℤ → Set (Vec d)
  | .cor, l => {x | l ≤ V.scale ∧ ∃ z ∈ cellIndex d l V.scale,
      x = V.centre + (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)}
  | F, l => {x | l ≤ F.top V.scale ∧ (∃ z : Fin d → ℤ, x = (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) ∧
      ∃ w : Fin d → ℤ,
        cube x l ⊆ cube ((3 : ℝ) ^ F.top V.scale • fun i ↦ (w i : ℝ)) (F.top V.scale) ∧
        V.IsNear (rotCube (V.rot : Mat d)
          ((3 : ℝ) ^ F.top V.scale • fun i ↦ (w i : ℝ)) (F.top V.scale))}

theorem countable_family (V : Window d) (F : Flavor) (l : ℤ) : (V.family F l).Countable := by
  cases F
  case cor =>
    refine (Set.countable_range fun z : Fin d → ℤ ↦
      V.centre + (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)).mono ?_
    rintro x ⟨_, z, _, rfl⟩
    exact ⟨z, rfl⟩
  all_goals
    refine (Set.countable_range fun z : Fin d → ℤ ↦ (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)).mono ?_
    rintro x ⟨_, ⟨z, rfl⟩, _⟩
    exact ⟨z, rfl⟩

end Window

/-! ### Distances -/

theorem rootVecNorm_sub_le (x y z : Vec d) :
    vecNorm (x - z) ≤ vecNorm (x - y) + vecNorm (y - z) := by
  unfold vecNorm
  simp only [WithLp.toLp_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

private theorem rootVecNorm_le_sqrt_mul {x : Vec d} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |x i| ≤ c) :
    vecNorm x ≤ Real.sqrt d * c := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  change vecNorm x ^ 2 ≤ _
  rw [vecNorm_sq_eq_vecNormSq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc vecNormSq x = ∑ i, |x i| ^ 2 := by
        change ∑ i, x i * x i = _
        exact Finset.sum_congr rfl fun i _ ↦ by rw [sq_abs, pow_two]
    _ ≤ ∑ _i : Fin d, c ^ 2 := Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = d * c ^ 2 := by simp

theorem rootVecNorm_rot {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x y : Vec d) : vecNorm (matVecMul R x - matVecMul R y) = vecNorm (x - y) := by
  rw [show matVecMul R x - matVecMul R y = matVecMul R (x - y) from
    (Matrix.mulVec_sub R x y).symm, vecNorm_matVecMul_orthogonal hR]

private theorem rootAbs_lt_of_mem_cube {x y : Vec d} {l : ℤ} (h : y ∈ cube x l) (i : Fin d) :
    |y i - x i| < (3 : ℝ) ^ l / 2 := by
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff] at h
  have := h i
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply] at this
  rw [abs_lt]
  constructor <;> linarith only [this.1, this.2]

namespace Window

variable (V : Window d)

theorem centre_mem_carrier : matVecMul (V.rot : Mat d) V.centre ∈ V.carrier := by
  refine ⟨V.centre, ⟨0, ?_, add_zero _⟩, rfl⟩
  rw [mem_openCubeSet_originCube_iff]
  intro i
  have : (0 : ℝ) < (3 : ℝ) ^ V.scale := zpow_pos three_pos _
  simp only [Pi.zero_apply]
  constructor <;> linarith only [this]

theorem nbhd_mono {a b : ℝ} (h : a ≤ b) : V.nbhd a ⊆ V.nbhd b := fun _ ⟨w, hw, hx⟩ ↦
  ⟨w, hw, hx.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) (zpow_nonneg zero_le_three _))⟩

variable [NeZero d]

private theorem rootSqrtScale_pos : 0 < Real.sqrt d * (3 : ℝ) ^ V.scale :=
  mul_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_neZero d))) (zpow_pos three_pos _)

omit [NeZero d] in
/-- Triangle inequality for neighbourhoods. -/
private theorem rootMem_nbhd_add {a b e : ℝ} {p q : Vec d} (hq : q ∈ V.nbhd a)
    (hpq : vecNorm (p - q) ≤ b * (Real.sqrt d * (3 : ℝ) ^ V.scale)) (he : a + b ≤ e) :
    p ∈ V.nbhd e := by
  obtain ⟨w, hw, hqw⟩ := hq
  refine V.nbhd_mono he ⟨w, hw, (rootVecNorm_sub_le p q w).trans_lt ?_⟩
  refine (add_lt_add_of_le_of_lt hpq hqw).trans_eq ?_
  ring

omit [NeZero d] in
theorem closure_nbhd_subset {a b : ℝ} (h : a < b) : closure (V.nbhd a) ⊆ V.nbhd b := by
  intro p hp
  have hε : 0 < (b - a) * (3 : ℝ) ^ V.scale := mul_pos (sub_pos.2 h) (zpow_pos three_pos _)
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.1 hp _ hε
  refine V.rootMem_nbhd_add (b := b - a) hq ?_ (add_sub_cancel a b).le
  refine (rootVecNorm_le_sqrt_mul hε.le fun i ↦ ?_).trans_eq (by ring)
  rw [dist_eq_norm] at hpq
  exact (norm_le_pi_norm (p - q) i).trans hpq.le

private theorem rootCarrier_subset_nbhd {a : ℝ} (ha : 0 < a) : V.carrier ⊆ V.nbhd a := fun p hp ↦ by
  refine ⟨p, hp, ?_⟩
  have : vecNorm (p - p) = 0 := by simp [vecNorm]
  rw [this, mul_assoc]
  exact mul_pos ha V.rootSqrtScale_pos

omit [NeZero d] in
private theorem rootRho2_pos : 0 < rho2 d := by
  unfold rho2
  positivity

/-- `07:92`: all cubes of the three families lie in `N_{ρ₂+9}(V)`. -/
theorem rotCube_family_subset {F : Flavor} {l : ℤ} {x : Vec d} (hx : x ∈ V.family F l) :
    rotCube (V.rot : Mat d) x l ⊆ V.nbhd (rho2 d + 9) := by
  have hR := V.rot.2
  have near : ∀ (t : ℤ) (y : Vec d), t ≤ V.scale + 2 → cube x l ⊆ cube y t →
      V.IsNear (rotCube (V.rot : Mat d) y t) →
      rotCube (V.rot : Mat d) x l ⊆ V.nbhd (rho2 d + 9) := by
    rintro t y ht hsub ⟨q, ⟨q', hq', rfl⟩, hqn⟩ _ ⟨p, hp, rfl⟩
    refine V.rootMem_nbhd_add (b := 9) hqn ?_ le_rfl
    rw [rootVecNorm_rot hR]
    refine (rootVecNorm_le_sqrt_mul (c := (3 : ℝ) ^ t) (zpow_nonneg zero_le_three _)
      fun i ↦ ?_).trans ?_
    · have h1 := rootAbs_lt_of_mem_cube (hsub hp) i
      have h2 := rootAbs_lt_of_mem_cube hq' i
      have h3 := abs_sub_le (p i) (y i) (q' i)
      rw [abs_sub_comm (y i)] at h3
      exact h3.trans (by linarith only [h1, h2])
    · have h9 : (3 : ℝ) ^ t ≤ 9 * (3 : ℝ) ^ V.scale := by
        refine (zpow_le_zpow_right₀ (by norm_num) ht).trans_eq ?_
        rw [zpow_add₀ three_ne_zero, mul_comm]
        norm_num
      exact (mul_le_mul_of_nonneg_left h9 (Real.sqrt_nonneg _)).trans_eq (by ring)
  cases F
  case pl =>
    obtain ⟨_, _, w, hsub, hnear⟩ := hx
    refine near _ _ ?_ hsub hnear
    change V.scale - 2 ≤ V.scale + 2
    lia
  case plus =>
    obtain ⟨_, _, w, hsub, hnear⟩ := hx
    exact near _ _ le_rfl hsub hnear
  case cor =>
    obtain ⟨hl, z, hz, rfl⟩ := hx
    rintro _ ⟨p, hp, rfl⟩
    refine V.rootMem_nbhd_add (a := 1) (b := 1)
      (V.rootCarrier_subset_nbhd one_pos V.centre_mem_carrier) ?_
      (by linarith only [rootRho2_pos (d := d)])
    rw [rootVecNorm_rot hR, one_mul]
    refine rootVecNorm_le_sqrt_mul (zpow_nonneg zero_le_three _) fun i ↦ ?_
    have h1 := rootAbs_lt_of_mem_cube hp i
    have h2 := (mem_openCubeSet_originCube_iff.1 hz) i
    have h2' : |(3 : ℝ) ^ l * (z i : ℝ)| < (3 : ℝ) ^ V.scale / 2 := by
      simp only [Pi.smul_apply, smul_eq_mul] at h2
      rw [abs_lt]
      constructor <;> linarith only [h2.1, h2.2]
    have h3 : (3 : ℝ) ^ l ≤ (3 : ℝ) ^ V.scale := zpow_le_zpow_right₀ (by norm_num) hl
    have h4 := abs_sub_le (p i) ((V.centre + (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) i) (V.centre i)
    have h5 : (V.centre + (3 : ℝ) ^ l • fun i ↦ (z i : ℝ)) i - V.centre i =
        (3 : ℝ) ^ l * (z i : ℝ) := by simp
    rw [h5] at h4
    change |p i - V.centre i| ≤ (3 : ℝ) ^ V.scale
    linarith only [h1, h2', h3, h4]

theorem closure_rotCube_family_subset {F : Flavor} {l : ℤ} {x : Vec d} (hx : x ∈ V.family F l) :
    closure (rotCube (V.rot : Mat d) x l) ⊆ V.nbhd (rhoC d + 3) :=
  (closure_mono (V.rotCube_family_subset hx)).trans
    (V.closure_nbhd_subset (by unfold rhoC; linarith only))

/-- `07:92`: `G_V ⊆ N_{ρ_c+1}(V)`. -/
theorem bigCube_subset : V.bigCube ⊆ V.nbhd (rhoC d + 1) := by
  rintro _ ⟨p, hp, rfl⟩
  have h0 : (0 : ℝ) < (3 : ℝ) ^ cG d := pow_pos three_pos _
  refine V.rootMem_nbhd_add (a := 1) (b := (3 : ℝ) ^ cG d)
    (V.rootCarrier_subset_nbhd one_pos V.centre_mem_carrier) ?_ (by unfold rhoC rho2; linarith only)
  rw [rootVecNorm_rot V.rot.2]
  have h3 : (3 : ℝ) ^ (V.scale + cG d) = (3 : ℝ) ^ cG d * (3 : ℝ) ^ V.scale := by
    rw [zpow_add₀ three_ne_zero, zpow_natCast, mul_comm]
  refine (rootVecNorm_le_sqrt_mul (c := (3 : ℝ) ^ (V.scale + cG d))
    (zpow_nonneg zero_le_three _) fun i ↦ ?_).trans_eq (by rw [h3]; ring)
  have h1 := rootAbs_lt_of_mem_cube hp i
  have h2 : (0 : ℝ) < (3 : ℝ) ^ (V.scale + cG d) := zpow_pos three_pos _
  exact h1.le.trans (by linarith only [h2])

theorem closure_bigCube_subset : closure V.bigCube ⊆ V.nbhd (rhoC d + 3) :=
  (closure_mono V.bigCube_subset).trans (V.closure_nbhd_subset (by linarith only))

omit [NeZero d] in
/-- `07:92`: the path cubes `R U_i(z)`, `i ≤ c`, `Rz ∈ N_{ρ_c}(V)`, lie in `N_{ρ_c+1}(V)`. -/
theorem rotCube_pathCentre_subset {T : Finset ℤ} {i : ℤ} (hi : i ≤ V.scale) {z : Vec d}
    (hz : matVecMul (V.rot : Mat d) z ∈ V.nbhd (rhoC d)) :
    rotCube (V.rot : Mat d) (pathCentre T i z) i ⊆ V.nbhd (rhoC d + 1) := by
  rintro _ ⟨p, hp, rfl⟩
  refine V.rootMem_nbhd_add (b := 1) hz ?_ le_rfl
  rw [rootVecNorm_rot V.rot.2, one_mul]
  refine rootVecNorm_le_sqrt_mul (zpow_nonneg zero_le_three _) fun k ↦ ?_
  have h1 := rootAbs_lt_of_mem_cube hp k
  have h2 := abs_pathCentre_sub_le T i z k
  have h3 : (3 : ℝ) ^ (i - 1) ≤ (3 : ℝ) ^ i := zpow_le_zpow_right₀ (by norm_num) (by lia)
  have h4 : (3 : ℝ) ^ i ≤ (3 : ℝ) ^ V.scale := zpow_le_zpow_right₀ (by norm_num) hi
  have h5 := abs_sub_le (p k) (pathCentre T i z k) (z k)
  change |p k - z k| ≤ (3 : ℝ) ^ V.scale
  linarith only [h1, h2, h3, h4, h5]

omit [NeZero d] in
theorem closure_rotCube_pathCentre_subset {T : Finset ℤ} {i : ℤ} (hi : i ≤ V.scale) {z : Vec d}
    (hz : matVecMul (V.rot : Mat d) z ∈ V.nbhd (rhoC d)) :
    closure (rotCube (V.rot : Mat d) (pathCentre T i z) i) ⊆ V.nbhd (rhoC d + 3) :=
  (closure_mono (V.rotCube_pathCentre_subset hi hz)).trans
    (V.closure_nbhd_subset (by linarith only))

end Window

/-- A cube of scale `c - 2` of the lattice lies in one of scale `c + 2`, so
`𝒜^pl_V ⊆ 𝒜^+_V`. -/
theorem Window.family_pl_subset_plus (V : Window d) (l : ℤ) :
    V.family .pl l ⊆ V.family .plus l := by
  rintro x ⟨hl, hx, w, hsub, hnear⟩
  set w' : Fin d → ℤ := fun i ↦ (w i + 40) / 81 with hw'
  have hparent : cube ((3 : ℝ) ^ (V.scale - 2) • fun i ↦ (w i : ℝ)) (V.scale - 2) ⊆
      cube ((3 : ℝ) ^ (V.scale + 2) • fun i ↦ (w' i : ℝ)) (V.scale + 2) := by
    intro p hp
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff]
    intro i
    have h1 := rootAbs_lt_of_mem_cube hp i
    rw [abs_lt, Pi.smul_apply, smul_eq_mul] at h1
    have h81 : (3 : ℝ) ^ (V.scale + 2) = 81 * (3 : ℝ) ^ (V.scale - 2) := by
      rw [show V.scale + 2 = V.scale - 2 + 4 by ring, zpow_add₀ three_ne_zero, mul_comm]
      norm_num
    have ha : -40 ≤ w i - 81 * w' i := by simp only [hw']; lia
    have hb : w i - 81 * w' i ≤ 40 := by simp only [hw']; lia
    have ha' : (-40 : ℝ) ≤ (w i : ℝ) - 81 * (w' i : ℝ) := by exact_mod_cast ha
    have hb' : (w i : ℝ) - 81 * (w' i : ℝ) ≤ 40 := by exact_mod_cast hb
    have h3 : (0 : ℝ) < (3 : ℝ) ^ (V.scale - 2) := zpow_pos three_pos _
    have m1 := mul_le_mul_of_nonneg_left ha' h3.le
    have m2 := mul_le_mul_of_nonneg_left hb' h3.le
    simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, h81]
    constructor <;> nlinarith only [h1.1, h1.2, m1, m2]
  refine ⟨hl.trans ?_, hx, w', hsub.trans hparent, ?_⟩
  · change V.scale - 2 ≤ V.scale + 2
    lia
  · exact hnear.mono (Set.inter_subset_inter_left _ (Set.image_mono hparent))

/-! ### The σ-algebras of a window -/

/-- `𝓕_{>c}`: the completed σ-algebra of the shells `j_k`, `k > c`. -/
@[expose, instance_reducible]
noncomputable def sigmaGT (M : ABKModel d) (c : ℤ) : MeasurableSpace (ℤ → ShellField d) :=
  completion M.P.toMeasure
    (⨆ k, ⨆ (_ : c < k), MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω k) inferInstance)

/-- `𝒰_V = 𝓕_{>c} ∨ 𝓕_{≤c}(ℝ^d ∖ closure N_{ρ₂}(V))`. -/
@[expose, instance_reducible]
noncomputable def outsideSigma (M : ABKModel d) (V : Window d) :
    MeasurableSpace (ℤ → ShellField d) :=
  sigmaGT M V.scale ⊔ sigmaLE M V.scale (closure (V.nbhd (rho2 d)))ᶜ

/-- `ℒ_V = 𝓕_{≤c_V}(N_{ρ_c+3}(V))`. -/
@[expose, instance_reducible]
noncomputable def localSigma (M : ABKModel d) (V : Window d) (cV : ℤ) :
    MeasurableSpace (ℤ → ShellField d) :=
  sigmaLE M cV (V.nbhd (rhoC d + 3))

end AnomalousScaling.Root
