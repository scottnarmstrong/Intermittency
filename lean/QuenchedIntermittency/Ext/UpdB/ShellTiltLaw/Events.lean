module

public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Prelim.Defs.Error
public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Fluctuation
public import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.Vertices
import AnomalousScaling.Frozen.Defs.sigmaLE
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.Pairing
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Perturb.SubcubeBudget
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Response
import AnomalousScaling.Root.Defs.Measurability
import AnomalousScaling.Weighted.TransferB.Shells
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import AnomalousScaling.Exports.ShellPolish
import AnomalousScaling.FirstOrder.Moments.Response
import QuenchedIntermittency.Ext.UpdB.ShellTiltLaw.CellField
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Field

/-! # The events of Step D5

Step D5 of `sections/13-bshells.tex`: the events `A_base`, `A_unmod(r)`, `A_sh(k)`, `A_fl(r)` and
`G_tot`, for arbitrary bounds. Up to null sets of the model law, each event depends only on the values
of the shells on the set `Vertex.read` of its vertex. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Homogenization.Book.Ch02 Algsuperdiff.Section4.Support
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root
open AnomalousScaling.TwoLevel AnomalousScaling.Fresh
open QuenchedIntermittency.ShellGrowth QuenchedIntermittency.ShellTilt QuenchedIntermittency.OrderTilt
open QuenchedIntermittency.OrderTiltEvent

namespace QuenchedIntermittency.ShellTiltLaw

variable {d : ℕ} [NeZero d]

/-- The far tiles of `□_r`: the lattice points `z` such that the cube `P = 3^{r_*} z + □_{r_*}`,
`r_* = r - 3L - 3`, lies in `□_r` and does not meet `□_{r - 2L + 1}`. -/
@[expose] def farTiles (d L : ℕ) (r : ℤ) : Set (Fin d → ℤ) :=
  {z | z ∈ cellIndex d (r - 3 * L - 3) r ∧
    Disjoint (cube ((3 : ℝ) ^ (r - 3 * L - 3) • fun i ↦ (z i : ℝ)) (r - 3 * L - 3))
      (cube 0 (r - 2 * L + 1))}

/-- `A_base`: `ℰ_{1/128}(□_r; 𝐚_r, σ̄_r) ≤ H` for `q - 2L ≤ r < q`; here `q = n_tilt`. -/
@[expose] def baseEvent (M : ABKModel d) (L : ℕ) (H : ℝ) (q : ℤ) : Set (ℤ → ShellField d) :=
  {ω | ∀ r, q - 2 * L ≤ r → r < q →
    homogErrorS (1 / 128) 1 0 r (coeffField M.nu r ω).toFun (sigmaBar M r) ≤ H}

/-- The error `ℰ_{1/256}(P; 𝐚_{r_*}, σ̄_{r_*})` of the cube `P = 3^{r_*} z + □_{r_*}`, `r_* = r - 3L - 3`. -/
@[expose] noncomputable def tileError (M : ABKModel d) (L : ℕ) (r : ℤ) (z : Fin d → ℤ)
    (ω : ℤ → ShellField d) : ℝ :=
  homogErrorS (1 / 256) 1 ((3 : ℝ) ^ (r - 3 * L - 3) • fun i ↦ (z i : ℝ)) (r - 3 * L - 3)
    (coeffField M.nu (r - 3 * L - 3) ω).toFun (sigmaBar M (r - 3 * L - 3))

/-- `A_unmod(r)`: `ℰ_{1/256}(P; 𝐚_{r_*}, σ̄_{r_*}) ≤ H` for the far tiles `P` of `□_r`. -/
@[expose] def unmodEvent (M : ABKModel d) (L : ℕ) (H : ℝ) (r : ℤ) : Set (ℤ → ShellField d) :=
  {ω | ∀ z ∈ farTiles d L r, tileError M L r z ω ≤ H}

/-- `A_sh(k)`: `M_k(□_{k+3L+10}) ≤ H`. -/
@[expose] def shellEvent (M : ABKModel d) (L : ℕ) (H : ℝ) (k : ℤ) : Set (ℤ → ShellField d) :=
  {ω | shellSize M.gamma k (cube 0 (k + 3 * L + 10)) (ω k) ≤ ENNReal.ofReal H}

/-- `ψ = ψ_fl^{(r)}[e_a]`: the function `ψ ∈ H¹₀(□_r)` solves
`-σ̄_{r_*} Δψ = ∇·(∑_{r_* < k ≤ r} (𝐣_k - 𝐅_k) e_a)`, `r_* = r - 3L - 3`. -/
@[expose] def IsFluctuation (M : ABKModel d) (F : ℤ → ShellField d) (L : ℕ) (r : ℤ) (a : Fin d)
    (ω : ℤ → ShellField d) (ψ : H10Function (cube (0 : Vec d) r)) : Prop :=
  IsDivFormWeakSolutionOn (fun _ ↦ sigmaBar M (r - 3 * L - 3) • (1 : Mat d)) (cube (0 : Vec d) r)
    ψ.toH1Function
    fun x ↦ matVecMul (∑ k ∈ Finset.Ioc (r - 3 * L - 3) r, (ω k x - F k x)) (Pi.single a 1)

/-- `A_fl(r)`: `M(□_l; ψ_fl^{(r)}[e_a]) ≤ H` for `l ∈ {r - J, r - J + 2, r}` and all `a`. -/
@[expose] def flucEvent (M : ABKModel d) (F : ℤ → ShellField d) (J L : ℕ) (H : ℝ) (r : ℤ) :
    Set (ℤ → ShellField d) :=
  {ω | ∀ (a : Fin d) (l : ℤ), l = r - J ∨ l = r - J + 2 ∨ l = r →
    ∀ ψ : H10Function (cube (0 : Vec d) r), IsFluctuation M F L r a ω ψ →
      cubeOscillation (cube (0 : Vec d) l) l ψ.toH1Function.toFun ≤ H}

/-- The good event of a vertex, with the bounds `Hu`, `Hs` and `Hf` of the errors, of the sizes of the
shells and of the fluctuations. -/
@[expose] def goodVertex (M : ABKModel d) (F : ℤ → ShellField d) (J L : ℕ) (Hu Hs Hf : ℝ) (q : ℤ) :
    Vertex → Set (ℤ → ShellField d)
  | .base => baseEvent M L Hu q
  | .unmod r => unmodEvent M L Hu r
  | .shell k => shellEvent M L Hs k
  | .fluc r => flucEvent M F J L Hf r

/-- `G_tot`, for `n_tilt = n - 3L - 10` and the bounds `Hu`, `Hs`, `Hf`; `LowerTailGood` is the event
that the series of the shells converges locally uniformly. -/
@[expose] def totalGood (M : ABKModel d) (F : ℤ → ShellField d) (J L : ℕ) (Hu Hs Hf : ℝ) (n m : ℤ) :
    Set (ℤ → ShellField d) :=
  {ω | Cutoff.LowerTailGood ω ∧ ω ∈ baseEvent M L Hu (n - 3 * L - 10) ∧
    (∀ r, n - 3 * L - 10 ≤ r → r ≤ m → ω ∈ unmodEvent M L Hu r) ∧
    (∀ k, n - 3 * L - 10 - 3 * L - 4 ≤ k → k ≤ m → ω ∈ shellEvent M L Hs k) ∧
    ∀ r, n ≤ r → r ≤ m → ω ∈ flucEvent M F J L Hf r}

theorem mem_totalGood_of_forall {M : ABKModel d} {F : ℤ → ShellField d} {J L : ℕ} {Hu Hs Hf : ℝ}
    {n m : ℤ} {ω : ℤ → ShellField d} (h : Cutoff.LowerTailGood ω)
    (h' : ∀ v ∈ Vertex.all L (n - 3 * L - 10) n m,
      ω ∈ goodVertex M F J L Hu Hs Hf (n - 3 * L - 10) v) : ω ∈ totalGood M F J L Hu Hs Hf n m :=
  ⟨h, h' .base (Vertex.mem_all.2 (.inl rfl)),
    fun r h1 h2 ↦ h' (.unmod r) (Vertex.mem_all.2 (.inr (.inl ⟨r, ⟨h1, h2⟩, rfl⟩))),
    fun k h1 h2 ↦ h' (.shell k) (Vertex.mem_all.2 (.inr (.inr (.inl ⟨k, ⟨h1, h2⟩, rfl⟩)))),
    fun r h1 h2 ↦ h' (.fluc r) (Vertex.mem_all.2 (.inr (.inr (.inr ⟨r, ⟨h1, h2⟩, rfl⟩))))⟩

omit [NeZero d] in
private theorem closure_cube_subset_ball (y : Vec d) (l : ℤ) :
    closure (cube y l) ⊆ {x | ‖x - y‖ ≤ (3 : ℝ) ^ l / 2} :=
  closure_minimal (fun _ hx ↦ (mem_cube_iff_norm_sub_lt.1 hx).le)
    (isClosed_le (by fun_prop) continuous_const)

omit [NeZero d] in
private theorem isOpen_cube (y : Vec d) (l : ℤ) : IsOpen (cube y l) := by
  have h : cube y l = {x | ‖x - y‖ < (3 : ℝ) ^ l / 2} := Set.ext fun _ ↦ mem_cube_iff_norm_sub_lt
  rw [h]
  exact isOpen_lt (by fun_prop) continuous_const

omit [NeZero d] in
/-- The closure of a far tile lies in the closed annulus observed by `A_unmod(r)`. -/
private theorem closure_farTile_subset {L : ℕ} {r : ℤ} {z : Fin d → ℤ} (hz : z ∈ farTiles d L r) :
    closure (cube ((3 : ℝ) ^ (r - 3 * L - 3) • fun i ↦ (z i : ℝ)) (r - 3 * L - 3)) ⊆
      {x | (3 : ℝ) ^ (r - 2 * L + 1) / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ (3 : ℝ) ^ r / 2} := by
  intro x hx
  constructor
  · by_contra h
    have h1 := hz.2.closure_left (isOpen_cube 0 _)
    refine Set.disjoint_left.1 h1 hx (mem_cube_iff_norm_sub_lt.2 ?_)
    rw [sub_zero]
    exact not_le.1 h
  · have h1 := perturb_subcube_subset (1 : Mat d) 0 (show r - 3 * L - 3 ≤ r by omega) hz.1
    rw [compare_rotCube_one, compare_rotCube_one, zero_add] at h1
    have h2 := closure_cube_subset_ball 0 r (closure_mono h1 hx)
    rwa [Set.mem_ofPred_eq, sub_zero] at h2

omit [NeZero d] in
/-- The coefficient field at a point observed in all shells of the cutoff. -/
private theorem measurable_coeffField_shellObs (M : ABKModel d) {l : ℤ} {U : ℤ → Set (Vec d)} {x : Vec d}
    (hx : ∀ k ≤ l, x ∈ U k) (i j : Fin d) :
    Measurable[completion M.P.toMeasure (shellObs U)] fun ω ↦ coeffField M.nu l ω x i j := by
  refine (measurable_coeffField_sigmaLE M M.nu le_rfl (Set.mem_singleton x) i j).mono ?_ le_rfl
  refine completion_mono _ (iSup₂_le fun k hk ↦ iSup₂_le fun y hy ↦ ?_)
  rw [Set.mem_singleton_iff.1 hy]
  refine le_trans ?_ (comap_le_shellObs U k)
  have h := (measurable_eval_shellValues (hx k hk)).comap_le
  refine le_trans (le_of_eq ?_) (MeasurableSpace.comap_mono h)
  rw [MeasurableSpace.comap_comp]
  rfl

private theorem measurable_error_shellObs (M : ABKModel d) {l : ℤ} {U : ℤ → Set (Vec d)} {y : Vec d}
    (hU : ∀ k ≤ l, closure (cube y l) ⊆ U k) {s : ℝ} (hs : 0 < s) :
    Measurable[completion M.P.toMeasure (shellObs U)] fun ω ↦
      homogErrorS s 1 y l (coeffField M.nu l ω).toFun (sigmaBar M l) := by
  let : MeasurableSpace (ℤ → ShellField d) := completion M.P.toMeasure (shellObs U)
  refine measurable_homogErrorS_of M.nu_pos (one_mem _) y l
    (fun ω i j ↦ (continuous_coeffField M.nu l ω).matrix_elem i j) (coeffField_add_swap M.nu l) ?_
    (fun ω ↦ coeffField_isUniformlyElliptic M.nu_pos l ω (rotCube_isDomain (one_mem _) y l).2.1)
    hs (Annealed.sigmaBar M l).2
  rintro n Q ⟨z, hz, rfl⟩ x hx i j
  have hsub := perturb_subcube_subset (1 : Mat d) y (show l - (n : ℤ) ≤ l by omega) hz
  rw [compare_rotCube_one y l] at hsub
  exact measurable_coeffField_shellObs M (fun k hk ↦ hU k hk (closure_mono hsub hx)) i j

theorem exists_isFluctuation (M : ABKModel d) (F : ℤ → ShellField d) (L : ℕ) (r : ℤ) (a : Fin d)
    (ω : ℤ → ShellField d) : ∃ ψ, IsFluctuation M F L r a ω ψ := by
  have hσ : 0 < sigmaBar M (r - 3 * L - 3) := (Annealed.sigmaBar M _).2
  let j : ShellField d := shellOfEntries
    (fun x ↦ (sigmaBar M (r - 3 * L - 3))⁻¹ • ∑ k ∈ Finset.Ioc (r - 3 * L - 3) r, (ω k x - F k x))
    (fun a b ↦ by
      have h (g : ShellField d) : ContDiff ℝ 2 fun x ↦ g x a b :=
        contDiff_pi.1 (contDiff_pi.1 g.contDiff_two a) b
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply]
      exact (ContDiff.sum fun k _ ↦ (h (ω k)).sub (h (F k))).const_smul _)
    fun x a b ↦ by
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply, (ω _).skew_entry x a b,
        (F _).skew_entry x a b, ← smul_neg, ← Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨ψ, hψ⟩ := exists_solvesLaplace r (Pi.single a 1) j
  refine ⟨ψ, (isDivFormWeakSolutionOn_iff_solvesLaplace hσ ψ _).2 ?_⟩
  have h1 (x : Vec d) : (sigmaBar M (r - 3 * L - 3))⁻¹ • matVecMul
      (∑ k ∈ Finset.Ioc (r - 3 * L - 3) r, (ω k x - F k x)) (Pi.single a 1) =
      matVecMul (j x) (Pi.single a 1) := by
    change _ • Matrix.mulVec _ _ = Matrix.mulVec _ _
    rw [← Matrix.smul_mulVec]
    rfl
  simpa only [h1] using hψ

/-- The fluctuation event through the vectors of the shells. -/
theorem mem_flucEvent_iff {M : ABKModel d} {F : ℤ → ShellField d} {J L : ℕ} (hJ : 2 ≤ J) {H : ℝ} {r : ℤ}
    {ω : ℤ → ShellField d} : ω ∈ flucEvent M F J L H r ↔
      ∀ (a : Fin d) (l : ℤ) (h : l ≤ r), l = r - J ∨ l = r - J + 2 ∨ l = r →
        (sigmaBar M (r - 3 * L - 3))⁻¹ * ‖∑ k ∈ Finset.Ioc (r - 3 * L - 3) r,
          shellOsc h (Pi.single a 1) (subShell (ω k) (F k))‖ ≤ H := by
  have hσ : 0 < sigmaBar M (r - 3 * L - 3) := (Annealed.sigmaBar M _).2
  constructor
  · intro hω a l h hl
    obtain ⟨ψ, hψ⟩ := exists_isFluctuation M F L r a ω
    rw [← cubeOscillation_eq_norm_sum h _ ω F _ hσ ψ hψ]
    exact hω a l hl ψ hψ
  · intro hω a l hl ψ hψ
    have h : l ≤ r := by omega
    rw [cubeOscillation_eq_norm_sum h _ ω F _ hσ ψ hψ]
    exact hω a l h hl

/-- The oscillation of the solution of finitely many centred shells on `□_r` depends only on their values
on the ball of radius `3^r`. -/
private theorem measurable_norm_sum_shellOsc {l r : ℤ} (h : l ≤ r) (ξ : Vec d) (K : Finset ℤ)
    (F : ℤ → ShellField d) {U : ℤ → Set (Vec d)}
    (hU : ∀ k ∈ K, {x : Vec d | ‖x‖ ≤ (3 : ℝ) ^ r} ⊆ U k) :
    Measurable[shellObs U] fun ω : ℤ → ShellField d ↦
      ‖∑ k ∈ K, shellOsc h ξ (subShell (ω k) (F k))‖ := by
  have h3 : (0 : ℝ) < 3 ^ r := by positivity
  let φ : ContDiffBump (0 : Vec d) := ⟨3 ^ r / 2, 3 ^ r, half_pos h3, half_lt_self h3⟩
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (φ : Vec d → ℝ) := φ.contDiff
  have hs (k : ℤ) (hk : k ∈ K) : tsupport (φ : Vec d → ℝ) ⊆ U k := by
    rw [φ.tsupport_eq]
    exact fun x hx ↦ hU k hk (mem_closedBall_zero_iff.1 hx)
  have h1 (j : ShellField d) : shellOsc h ξ j = shellOsc h ξ (cellField φ hφ j) := by
    have h2 := shellOsc_eq_sum h Finset.univ ξ (fun _ : Fin 1 ↦ cellField φ hφ j) (j := j) fun x hx ↦ by
      have hx' : x ∈ Metric.closedBall (0 : Vec d) φ.rIn := by
        have := (mem_cube_iff_norm_sub_lt.1 hx).le
        rwa [mem_closedBall_iff_norm]
      rw [Fin.sum_univ_one, cellField_apply, φ.one_of_mem_closedBall hx', one_smul]
    rwa [Fin.sum_univ_one] at h2
  let G (J : K → ShellField d) : ℝ := ‖∑ k : K, (shellOsc h ξ (J k) - shellOsc h ξ (F k))‖
  have hG : Continuous G := (continuous_finsetSum _ fun k _ ↦
    ((continuous_shellOsc h ξ).comp (continuous_apply k)).sub continuous_const).norm
  have he : (fun ω : ℤ → ShellField d ↦ ‖∑ k ∈ K, shellOsc h ξ (subShell (ω k) (F k))‖) =
      fun ω ↦ G fun k ↦ cellField φ hφ (ω k) := by
    funext ω
    simp only [G, ← h1, shellOsc_subShell]
    rw [← Finset.sum_coe_sort]
  rw [he]
  refine hG.measurable.comp (@measurable_pi_iff _ _ _ (shellObs U) _ _ |>.2 fun k ↦ ?_)
  have h2 : Measurable[(shellValues (U k)).comap fun ω : ℤ → ShellField d ↦ ω k]
      fun ω : ℤ → ShellField d ↦ cellField φ hφ (ω k) :=
    (measurable_cellField hφ (hs k k.2)).comp (comap_measurable _)
  exact h2.mono (comap_le_shellObs U k) le_rfl

private theorem measurableSet_fluc (M : ABKModel d) (F : ℤ → ShellField d) {J : ℕ} (hJ : 2 ≤ J)
    (L : ℕ) (Hf : ℝ) (q r : ℤ) :
    MeasurableSet[shellObs (Vertex.read d L q (.fluc r))] (flucEvent M F J L Hf r) := by
  let : MeasurableSpace (ℤ → ShellField d) := shellObs (Vertex.read d L q (.fluc r))
  have he : flucEvent M F J L Hf r = ⋂ a : Fin d, ⋂ l : ℤ, ⋂ h : l ≤ r,
      ⋂ _ : l = r - J ∨ l = r - J + 2 ∨ l = r,
        {ω | (sigmaBar M (r - 3 * L - 3))⁻¹ * ‖∑ k ∈ Finset.Ioc (r - 3 * L - 3) r,
          shellOsc h (Pi.single a 1) (subShell (ω k) (F k))‖ ≤ Hf} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_flucEvent_iff hJ
  rw [he]
  refine .iInter fun a ↦ .iInter fun l ↦ .iInter fun h ↦ .iInter fun _ ↦ measurableSet_le
    (Measurable.const_mul (measurable_norm_sum_shellOsc h _ _ F (U := Vertex.read d L q (.fluc r)) fun k hk x hx ↦
      ⟨Finset.mem_Ioc.1 hk, hx⟩) _) measurable_const

private theorem baseEvent_eq (M : ABKModel d) (L : ℕ) (H : ℝ) (q : ℤ) :
    baseEvent M L H q = ⋂ r : ℤ, ⋂ _ : q - 2 * L ≤ r, ⋂ _ : r < q,
      {ω | homogErrorS (1 / 128) 1 0 r (coeffField M.nu r ω).toFun (sigmaBar M r) ≤ H} := by
  ext ω; simp only [Set.mem_iInter]; rfl

private theorem unmodEvent_eq (M : ABKModel d) (L : ℕ) (H : ℝ) (r : ℤ) :
    unmodEvent M L H r = ⋂ z : Fin d → ℤ, ⋂ _ : z ∈ farTiles d L r, {ω | tileError M L r z ω ≤ H} := by
  ext ω; simp only [Set.mem_iInter]; rfl

/-- **Locality and measurability of the events**: up to null sets of the model law, the event of a
vertex depends only on the values of the shells on the set of the vertex. -/
theorem measurableSet_goodVertex_read (M : ABKModel d) (F : ℤ → ShellField d) {J : ℕ} (hJ : 2 ≤ J)
    (L : ℕ) (Hu Hs Hf : ℝ) (q : ℤ) (v : Vertex) :
    MeasurableSet[completion M.P.toMeasure (shellObs (Vertex.read d L q v))]
      (goodVertex M F J L Hu Hs Hf q v) := by
  have hle : shellObs (Vertex.read d L q v) ≤
    completion M.P.toMeasure (shellObs (Vertex.read d L q v)) := le_sup_left
  cases v with
  | base =>
    let : MeasurableSpace (ℤ → ShellField d) := completion M.P.toMeasure (shellObs (Vertex.read d L q .base))
    rw [goodVertex, baseEvent_eq]
    refine .iInter fun r ↦ .iInter fun _ ↦ .iInter fun hr ↦ measurableSet_le
      (measurable_error_shellObs M (U := Vertex.read d L q .base) (fun k hk x hx ↦ ⟨by omega, ?_⟩) (by norm_num)) measurable_const
    have h1 := closure_cube_subset_ball 0 r hx
    rw [Set.mem_ofPred_eq, sub_zero] at h1
    refine h1.trans (div_le_div_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega))
      two_pos.le)
  | unmod r =>
    let : MeasurableSpace (ℤ → ShellField d) :=
      completion M.P.toMeasure (shellObs (Vertex.read d L q (.unmod r)))
    rw [goodVertex, unmodEvent_eq]
    exact .iInter fun z ↦ .iInter fun hz ↦ measurableSet_le (measurable_error_shellObs M
      (U := Vertex.read d L q (.unmod r)) (fun k hk x hx ↦ ⟨hk, closure_farTile_subset hz hx⟩) (by norm_num)) measurable_const
  | shell k =>
    refine hle _ ?_
    let : MeasurableSpace (ℤ → ShellField d) := shellObs (Vertex.read d L q (.shell k))
    refine measurableSet_le (Weighted.measurable_shellSize_of_eval M.gamma k
      (isOpen_cube 0 (k + 3 * L + 10)) subset_rfl fun x hx a b ↦ ?_) measurable_const
    have hx' : x ∈ Vertex.read d L q (.shell k) k := by
      have h1 := (mem_cube_iff_norm_sub_lt.1 hx).le
      rw [sub_zero] at h1
      exact ⟨rfl, h1⟩
    have h2 : Measurable fun ω : ℤ → ShellField d ↦ ω k x :=
      Measurable.mono ((measurable_eval_shellValues hx').comp (comap_measurable _))
        (comap_le_shellObs _ k) le_rfl
    exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h2)
  | fluc r => exact hle _ (measurableSet_fluc M F hJ L Hf q r)

/-- The event of a vertex is measurable for the completed law. -/
theorem measurableSet_goodVertex (M : ABKModel d) (F : ℤ → ShellField d) {J : ℕ} (hJ : 2 ≤ J)
    (L : ℕ) (Hu Hs Hf : ℝ) (q : ℤ) (v : Vertex) :
    MeasurableSet (goodVertex M F J L Hu Hs Hf q v) := by
  cases v with
  | base =>
    rw [goodVertex, baseEvent_eq]
    exact .iInter fun r ↦ .iInter fun _ ↦ .iInter fun _ ↦ measurableSet_le
      (FirstOrder.foMeasurable_homogErrorS M r 0 r (by norm_num) (Annealed.sigmaBar M r).2)
      measurable_const
  | unmod r =>
    rw [goodVertex, unmodEvent_eq]
    exact .iInter fun z ↦ .iInter fun _ ↦ measurableSet_le
      (FirstOrder.foMeasurable_homogErrorS M _ _ _ (by norm_num) (Annealed.sigmaBar M _).2)
      measurable_const
  | shell k =>
    exact measurableSet_le ((measurable_shellSize M.gamma k _).comp (measurable_pi_apply k))
      measurable_const
  | fluc r => exact shellObs_le _ _ (measurableSet_fluc M F hJ L Hf q r)

end QuenchedIntermittency.ShellTiltLaw
