module

public import AZCondensed.Frozen.Defs.homogenizationError
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Book.Ch02.Dilation
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.CoarseGraining.Translation

/-! # The response error under a spatial change of scale -/

public section

open Homogenization Homogenization.Book.Ch01
open scoped Pointwise

namespace AZCondensed.Local.OneCube

variable {d : ℕ}

/-- The affine map of ratio `3^n` carries a cube of scale `l` to scale `n+l`. -/
theorem cube_affine_scale (z x : Vec d) (n l : ℤ) :
    translateSet z ((3 : ℝ) ^ n • cube x l) = cube ((3 : ℝ) ^ n • x + z) (n + l) := by
  let r : ℝ := (3 : ℝ) ^ n
  have hr : 0 < r := by dsimp [r]; positivity
  ext y
  rw [mem_translateSet_iff_sub_mem, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne',
    AZCondensed.Prelim.mem_cube_iff_coord, AZCondensed.Prelim.mem_cube_iff_coord]
  have hrad : (3 : ℝ) ^ (n + l) = r * (3 : ℝ) ^ l :=
    zpow_add₀ (by norm_num) n l
  rw [hrad]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  constructor
  · intro h i
    have hi := mul_lt_mul_of_pos_left (h i) hr
    rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr] at hi
    have he : r * (r⁻¹ * (y i - z i) - x i) = y i - (r * x i + z i) := by
      field_simp [hr.ne']
      ring
    rw [he] at hi
    linarith only [hi]
  · intro h i
    have hi := div_lt_div_of_pos_right (h i) hr
    rw [← abs_of_pos hr, ← abs_div, abs_of_pos hr] at hi
    have he : (y i - (r * x i + z i)) / r = r⁻¹ * (y i - z i) - x i := by
      field_simp [hr.ne']
      ring
    rw [he] at hi
    have hrad : (1 / 2 : ℝ) * (r * (3 : ℝ) ^ l) / r = (1 / 2) * (3 : ℝ) ^ l := by
      field_simp [hr.ne']
    rwa [hrad] at hi

private theorem responseJ_dilate_set {U V : Set (Vec d)} {r : ℝ} (hr : 0 < r)
    (hV : V = r • U) (a : CoeffField d) (p q : Vec d) :
    ResponseJ V p q a = ResponseJ U p q (fun x ↦ a (r • x)) := by
  unfold ResponseJ
  congr 1
  ext s
  constructor
  · rintro ⟨v, rfl⟩
    let u : H1Function U := v.toH1.undilateSet hr hV
    have hg (x : Vec d) : u.grad x = v.toH1.grad (r • x) :=
      H1Function.undilateSet_grad hr hV v.toH1 x
    have hS : IsSolenoidalOn U (fun x ↦ matVecMul (a (r • x)) (u.grad x)) := by
      simp only [hg]
      exact Book.Ch02.IsSolenoidalOn.undilateSet hr hV v.isHarmonic.2
    let w : AHarmonicFunction (fun x ↦ a (r • x)) U := ⟨u, u.isPotentialOn, hS⟩
    refine ⟨w, ?_⟩
    let K := scalarResponseIntegrand V a p q v
    change volumeAverage V K = _
    have h := volumeAverage_smul_set_comp_smul_of_pos hr U K
    rw [← hV] at h
    refine h.trans (congrArg (volumeAverage U) ?_)
    funext x
    simp only [K, scalarResponseIntegrand, w, hg]
  · rintro ⟨u, rfl⟩
    let v : H1Function V := u.toH1.dilateSet hr hV
    have hg (x : Vec d) : v.grad x = u.toH1.grad (r⁻¹ • x) :=
      H1Function.dilateSet_grad hr hV u.toH1 x
    have hinv (x : Vec d) : r • (r⁻¹ • x) = x := smul_inv_smul₀ hr.ne' x
    have hS : IsSolenoidalOn V (fun x ↦ matVecMul (a x) (v.grad x)) := by
      simpa only [hg, hinv] using Book.Ch02.IsSolenoidalOn.dilateSet hr hV u.isHarmonic.2
    let w : AHarmonicFunction a V := ⟨v, v.isPotentialOn, hS⟩
    refine ⟨w, ?_⟩
    let K := scalarResponseIntegrand V a p q w
    change _ = volumeAverage V K
    have h := volumeAverage_smul_set_comp_smul_of_pos hr U K
    rw [← hV] at h
    refine (congrArg (volumeAverage U) ?_).trans h.symm
    funext x
    simp only [K, scalarResponseIntegrand, w, hg, inv_smul_smul₀ hr.ne']

private theorem atom_affine (z x : Vec d) (n l : ℤ) (a : CoeffField d) (σ : ℝ) :
    homogenizationAtom (cube ((3 : ℝ) ^ n • x + z) (n+l)) a σ =
      homogenizationAtom (cube x l) (fun y ↦ a ((3 : ℝ) ^ n • y + z)) σ := by
  rw [← cube_affine_scale]
  have h (b : CoeffField d) (p q : Vec d) :
      ResponseJ (translateSet z ((3 : ℝ) ^ n • cube x l)) p q b =
        ResponseJ (cube x l) p q (fun y ↦ b ((3 : ℝ) ^ n • y + z)) := by
    rw [ResponseJ_translateSet_eq_translateCoeffField,
      responseJ_dilate_set (by positivity : 0 < (3 : ℝ) ^ n) rfl]
    rfl
  unfold homogenizationAtom
  congr 1
  ext s
  constructor
  · rintro ⟨b, hb | hb, e, he, rfl⟩ <;> subst b
    · exact ⟨_, Or.inl rfl, e, he, h a _ _⟩
    · exact ⟨_, Or.inr rfl, e, he, h (fun x ↦ matTranspose (a x)) _ _⟩
  · rintro ⟨b, hb | hb, e, he, rfl⟩ <;> subst b
    · exact ⟨_, Or.inl rfl, e, he, (h a _ _).symm⟩
    · exact ⟨_, Or.inr rfl, e, he, (h (fun x ↦ matTranspose (a x)) _ _).symm⟩

/-- Pulling a translated triadic cube back to the unit cube preserves its
multiscale error. The summation depth and all cell indices are unchanged. -/
theorem homogenizationError_pullback_unit (z : Vec d) (n : ℤ) (a : CoeffField d)
    (s σ : ℝ) :
    homogenizationError z n s a σ =
      homogenizationError 0 0 s (fun y ↦ a ((3 : ℝ) ^ n • y + z)) σ := by
  unfold homogenizationError
  congr 2
  apply tsum_congr
  intro j
  congr 1
  let l : ℤ := -(j : ℤ)
  have he (i : Fin d → ℤ) : i ∈ cellIndex d (n+l) n ↔ i ∈ cellIndex d l 0 := by
    change (3 : ℝ) ^ (n+l) • (fun k ↦ (i k : ℝ)) ∈ openCubeSet (originCube d n) ↔
      (3 : ℝ) ^ l • (fun k ↦ (i k : ℝ)) ∈ openCubeSet (originCube d 0)
    have h := cube_affine_scale (0 : Vec d) 0 n 0
    simp only [smul_zero, add_zero, cube, zero_vadd] at h
    rw [← h, mem_translateSet_iff_sub_mem, sub_zero, Set.mem_smul_set_iff_inv_smul_mem₀
      (zpow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0)), zpow_add₀ (by norm_num) n l,
      mul_smul, inv_smul_smul₀ (zpow_ne_zero _ (by norm_num : (3 : ℝ) ≠ 0))]
  have hf (i : Fin d → ℤ) :
      homogenizationAtom (cube (z + (3 : ℝ) ^ (n+l) • fun k ↦ (i k : ℝ)) (n+l)) a σ =
        homogenizationAtom (cube ((3 : ℝ) ^ l • fun k ↦ (i k : ℝ)) l)
          (fun y ↦ a ((3 : ℝ) ^ n • y + z)) σ := by
    rw [add_comm z, zpow_add₀ (by norm_num) n l, mul_smul, atom_affine]
  rw [show n - (j : ℤ) = n + l by omega, show 0 - (j : ℤ) = l by omega]
  change (⨆ i : cellIndex d (n+l) n, homogenizationAtom
      (cube (z + (3 : ℝ) ^ (n+l) • fun k ↦ (i.1 k : ℝ)) (n+l)) a σ) =
    ⨆ i : cellIndex d l 0, homogenizationAtom
      (cube (0 + (3 : ℝ) ^ l • fun k ↦ (i.1 k : ℝ)) l)
        (fun y ↦ a ((3 : ℝ) ^ n • y + z)) σ
  simp only [hf, zero_add]
  unfold iSup
  congr 1
  ext r
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i.1, (he i.1).1 i.2⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i.1, (he i.1).2 i.2⟩, rfl⟩

end AZCondensed.Local.OneCube
