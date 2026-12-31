module

public import AnomalousScaling.SecondOrder.Crude.Chain
public import AnomalousScaling.Prelim.Pullback.Environment
import AnomalousScaling.Frozen.eq_freshMatrix_iff
import AnomalousScaling.Prelim.Pullback.Cells
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.TwoLevel.Defs.LinearSlope

/-!
# Translations of the chain objects

The vectors `η`, the fresh matrices `T` and the remainders `r` of the chain of cubes
(`sections/11-second-order.tex:127-129`) are covariant under translations of the environment by
vectors `3^n w ∈ 3^{l-2}ℤ^d` (Lemma l.pre.pullback), `l` the larger scale.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.TwoLevel

namespace AnomalousScaling.SecondOrder

variable {d : ℕ}

private theorem so_translate_comp (y y' : Vec d) (ω : ℤ → ShellField d) :
    envPull 1 y (envPull 1 y' ω) = envPull 1 (y + y') ω := by
  have happ : ∀ (y : Vec d) (ω : ℤ → ShellField d) (k : ℤ) (z : Vec d),
      envPull 1 y ω k z = ω k (z + y) := by
    intro y ω k z
    have h1 : matTranspose (1 : Mat d) = 1 := Matrix.transpose_one
    have h2 : matVecMul (1 : Mat d) (z + y) = z + y := Matrix.one_mulVec _
    change shellPull 1 y (ω k) z = _
    rw [shellPull_apply, rigidPull, h1, h2, Matrix.one_mul, Matrix.mul_one]
  exact funext fun k ↦ ShellField.ext fun z ↦ by simp only [happ, add_assoc]

private theorem so_latticePt_add (n : ℤ) (u v : Fin d → ℤ) :
    latticePt n (u + v) = latticePt n u + latticePt n v := by
  funext i
  simp [latticePt, mul_add]

/-- The fresh matrix of the cube `3^n w + □_l` on `3^n (w + a) + □_{k-2}` is that of `□_l` on
`3^n a + □_{k-2}` in the translated environment. -/
private theorem so_freshMatrix_translate (M : ABKModel d) {n k l : ℤ} (hk : n + 2 ≤ k)
    (hkl : k ≤ l) {a : Fin d → ℤ} (ha : a ∈ subcubeIndex d n (k - 2) (l - 2)) (w : Fin d → ℤ)
    (h₁ : MeasurableSet (cube (latticePt n (w + a)) (k - 2)) ∧
      cube (latticePt n (w + a)) (k - 2) ⊆ cube (latticePt n w) l ∧
      0 < volume (cube (latticePt n (w + a)) (k - 2)))
    (h₀ : MeasurableSet (cube (latticePt n a) (k - 2)) ∧
      cube (latticePt n a) (k - 2) ⊆ cube (latticePt n 0) l ∧
      0 < volume (cube (latticePt n a) (k - 2)))
    (ω : ℤ → ShellField d) :
    freshMatrix M (latticePt n w) l (l - k).toNat (cube (latticePt n (w + a)) (k - 2)) h₁ ω =
      freshMatrix M (latticePt n 0) l (l - k).toNat (cube (latticePt n a) (k - 2)) h₀
        (envPull 1 (latticePt n w) ω) := by
  have := neZero_of_model M
  have hs : n + 2 ≤ k ∧ k ≤ k ∧ k ≤ l := ⟨hk, le_rfl, hkl⟩
  let i : pairIndex d n k k l := ⟨(a, a), ha, by
    rw [sub_self]
    refine ⟨fun _ ↦ dvd_zero _, ?_⟩
    rw [cellIndex, Set.mem_ofPred, mem_openCubeSet_originCube_iff]
    intro j
    have : (0 : ℝ) < (3 : ℝ) ^ (k - 2) := zpow_pos three_pos _
    simp only [Pi.smul_apply, Pi.zero_apply, Int.cast_zero, smul_zero]
    constructor <;> linarith⟩
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hT : windowFresh M hs 1 (latticePt n w) i ω =
      blockFresh M hs i (envPull 1 (latticePt n w) ω) := by
    rw [windowFresh, show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one]
  change _ = blockFresh M hs i (envPull 1 (latticePt n w) ω)
  rw [← hT]
  symm
  refine (eq_freshMatrix_iff M _ _ _ _ h₁ ω _).2 fun ξ ↦ ?_
  have hrot : rotCube (1 : Mat d) (latticePt n w) l = cube (latticePt n w) l :=
    compare_rotCube_one _ _
  have hF : MemLp (fun p ↦ matVecMul (shellBand ω k l p) ξ) 2
      (volume.restrict (rotCube (1 : Mat d) (latticePt n w) l)) :=
    memLp_shellBand_mulVec ω k l (rotCube_isDomain h1 _ l).2.1
      (rotCube_isDomain h1 _ l).1.measurableSet (hrot ▸ memLp_two_const_cube _ l ξ)
  refine (matVecMul_windowFresh M hs h1 _ i ω ξ (hF.toLp _) hF.coeFn_toLp).trans ?_
  rw [compare_rotCube_one, ← so_latticePt_add]
  have key : ∀ (U : Set (Vec d)) (_ : U = cube (latticePt n w) l)
      (hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty) (c : ℤ) (g : ℕ) (_ : l - g = c)
      (hc : IsUniformlyElliptic U fun _ ↦ sigmaBar M c • (1 : Mat d)) (G : VectorL2 U)
      (_ : G =ᵐ[volume.restrict U] fun p ↦ matVecMul (shellBand ω c l p) ξ),
      volumeAverageVec (cube (latticePt n (w + a)) (k - 2))
          (fun p ↦ solutionGrad U hU (fun _ ↦ sigmaBar M c • (1 : Mat d)) hc ξ G p - ξ) =
        freshAverage M (latticePt n w) l g (cube (latticePt n (w + a)) (k - 2)) ω ξ := by
    rintro U rfl hU c g rfl hc G hG
    have : G = (memLp_freshForcing (latticePt n w) l g ω ξ).toLp _ :=
      Lp.ext (hG.trans (MemLp.coeFn_toLp _).symm)
    rw [this]
    rfl
  exact key _ hrot _ _ _ (by omega) _ _ hF.coeFn_toLp

/-- The centres of the windows are covariant under translations by `3^{l-2}ℤ^d`. -/
theorem soCentre_translate {n k l : ℤ} (hk : n + 2 ≤ k) (hkl : k ≤ l) {w : Fin d → ℤ}
    (hw : ∀ j, (3 : ℤ) ^ (l - 2 - n).toNat ∣ w j) (y : Fin d → ℤ) :
    soCentre n k (w + y) = w + soCentre n k y := by
  refine soCentre_eq hk (fun j ↦ dvd_add ((pow_dvd_pow 3 (by omega)).trans (hw j))
    (soCentre_dvd n k y j)) ?_
  rw [add_sub_add_left_eq_sub]
  exact sub_soCentre_mem hk y

/-- `η` is covariant under translations. -/
theorem soEta_translate [NeZero d] (M : ABKModel d) {n l : ℤ} (hl : n + 2 ≤ l) {w : Fin d → ℤ}
    (hw : ∀ j, (3 : ℤ) ^ (l - 2 - n).toNat ∣ w j) (e' : Vec d) (y : Fin d → ℤ)
    (ω : ℤ → ShellField d) :
    soEta M hl e' (w + y) ω = soEta M hl e' y (envPull 1 (latticePt n w) ω) := by
  set c := soCentre n l y with hc
  have hy : y - c - 0 ∈ cellIndex d n (l - 2) := by
    rw [sub_zero]
    exact sub_soCentre_mem hl y
  have key : ∀ (c₁ z₁ : Fin d → ℤ) (_ : c₁ = w + c) (_ : z₁ = w + y)
      (h : w + y - soCentre n l (w + y) ∈ cellIndex d n (l - 2))
      (h₁ : w + c + (y - c) - (w + c) ∈ cellIndex d n (l - 2)),
      soCentre n l (w + y) = c₁ → ∀ η : ℤ → ShellField d,
        cellMatrix M.nu_pos hl h η = cellMatrix M.nu_pos hl h₁ η := by
    rintro c₁ z₁ rfl rfl h h₁ he η
    have : ∀ (u v v' : Fin d → ℤ) (_ : v = v') (h : u - v ∈ cellIndex d n (l - 2)) (u' : Fin d → ℤ)
        (_ : u = u') (h' : u' - v' ∈ cellIndex d n (l - 2)),
        cellMatrix M.nu_pos hl h η = cellMatrix M.nu_pos hl h' η := by
      rintro u v _ rfl h _ rfl h'
      rfl
    exact this _ _ _ he _ _ (by abel) _
  have hbase : ∀ (u u' : Fin d → ℤ) (_ : u = u') (h : u - c ∈ cellIndex d n (l - 2))
      (h' : u' - c ∈ cellIndex d n (l - 2)) (η : ℤ → ShellField d),
      cellMatrix M.nu_pos hl h η = cellMatrix M.nu_pos hl h' η := by
    rintro u _ rfl h h' η
    rfl
  have h1 : w + c + (y - c) - (w + c) ∈ cellIndex d n (l - 2) := by
    rw [add_sub_cancel_left]
    exact sub_soCentre_mem hl y
  have h2 : c + (y - c) - c ∈ cellIndex d n (l - 2) := by
    rw [add_sub_cancel_left]
    exact sub_soCentre_mem hl y
  unfold soEta
  refine congrArg (fun A ↦ matVecMul (matTranspose A) e') ?_
  rw [key _ _ rfl rfl _ h1 (soCentre_translate hl le_rfl hw y),
    hbase y (c + (y - c)) (by abel) _ h2,
    cellMatrix_translate M.nu_pos hl (w + c) hy h1, cellMatrix_translate M.nu_pos hl c hy h2,
    so_translate_comp]
  have : latticePt n (w + c) = latticePt n c + latticePt n w := by
    rw [so_latticePt_add, add_comm]
  exact congrArg (fun x ↦ cellMatrix M.nu_pos hl hy (envPull 1 x ω)) this

/-- `T` is covariant under translations. -/
theorem soFresh_translate (M : ABKModel d) {n k l : ℤ} (hk : n + 2 ≤ k) (hkl : k ≤ l)
    {w : Fin d → ℤ} (hw : ∀ j, (3 : ℤ) ^ (l - 2 - n).toNat ∣ w j) (y : Fin d → ℤ)
    (ω : ℤ → ShellField d) :
    soFresh M hk hkl (w + y) ω = soFresh M hk hkl y (envPull 1 (latticePt n w) ω) := by
  set c := soCentre n l y with hc
  set a := soCentre n k y - c with ha
  have hmem : a ∈ subcubeIndex d n (k - 2) (l - 2) := soCentre_sub_mem hk hkl y
  have h₀ : MeasurableSet (cube (latticePt n a) (k - 2)) ∧
      cube (latticePt n a) (k - 2) ⊆ cube (latticePt n 0) l ∧
      0 < volume (cube (latticePt n a) (k - 2)) :=
    subcube_subset_cube (by omega) hkl (by rwa [sub_zero])
  have htr : ∀ v : Fin d → ℤ, MeasurableSet (cube (latticePt n (v + a)) (k - 2)) ∧
      cube (latticePt n (v + a)) (k - 2) ⊆ cube (latticePt n v) l ∧
      0 < volume (cube (latticePt n (v + a)) (k - 2)) := fun v ↦
    subcube_subset_cube (by omega) hkl (by rwa [add_sub_cancel_left])
  have key : ∀ (z z' u u' : Fin d → ℤ) (_ : z = z') (_ : u = u') (g : ℕ)
      (h : MeasurableSet (cube (latticePt n u) (k - 2)) ∧
        cube (latticePt n u) (k - 2) ⊆ cube (latticePt n z) l ∧
        0 < volume (cube (latticePt n u) (k - 2)))
      (h' : MeasurableSet (cube (latticePt n u') (k - 2)) ∧
        cube (latticePt n u') (k - 2) ⊆ cube (latticePt n z') l ∧
        0 < volume (cube (latticePt n u') (k - 2))) (η : ℤ → ShellField d),
      freshMatrix M (latticePt n z) l g (cube (latticePt n u) (k - 2)) h η =
        freshMatrix M (latticePt n z') l g (cube (latticePt n u') (k - 2)) h' η := by
    rintro z _ u _ rfl rfl g h h' η
    rfl
  have hck : soCentre n k y = c + a := by rw [ha, add_sub_cancel]
  have h1 : soCentre n l (w + y) = w + c := soCentre_translate (hk.trans hkl) le_rfl hw y
  have h2 : soCentre n k (w + y) = w + c + a := by
    rw [soCentre_translate hk hkl hw y, hck, add_assoc]
  unfold soFresh
  rw [key _ _ _ _ h1 h2 _ _ (htr (w + c)), key _ _ _ _ hc.symm hck _ _ (htr c),
    so_freshMatrix_translate M hk hkl hmem (w + c) _ h₀,
    so_freshMatrix_translate M hk hkl hmem c _ h₀, so_translate_comp]
  have : latticePt n (w + c) = latticePt n c + latticePt n w := by
    rw [so_latticePt_add, add_comm]
  exact congrArg (fun x ↦ freshMatrix M (latticePt n 0) l (l - k).toNat _ h₀ (envPull 1 x ω)) this

/-- `r` is covariant under translations by `3^{l-2}ℤ^d`, `l` the larger scale. -/
theorem soRem_translate [NeZero d] (M : ABKModel d) {n k l : ℤ} (hk : n + 2 ≤ k) (hkl : k ≤ l)
    {w : Fin d → ℤ} (hw : ∀ j, (3 : ℤ) ^ (l - 2 - n).toNat ∣ w j) (e' : Vec d) (y : Fin d → ℤ)
    (ω : ℤ → ShellField d) :
    soRem M hk hkl e' (w + y) ω = soRem M hk hkl e' y (envPull 1 (latticePt n w) ω) := by
  unfold soRem
  rw [soEta_translate M (hk.trans hkl) hw,
    soEta_translate M hk (fun j ↦ (pow_dvd_pow 3 (by omega)).trans (hw j)),
    soFresh_translate M hk hkl hw]

end AnomalousScaling.SecondOrder
