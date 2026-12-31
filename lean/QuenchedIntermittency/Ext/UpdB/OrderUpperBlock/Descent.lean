module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.Readout
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.HomogDet.Transport
import QuenchedIntermittency.Separation.Growth.Induction.Descent
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Solution
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.Shared.WindowCoord
import AnomalousScaling.TwoLevel.Window.Motion

/-! # Descent on the cubes centred at a point

The zero-forcing excess iteration of `Separation.Growth.Induction.Descent`, at a
general centre and with the slope and the excess read on the same cube. It is used
twice in Step 5d of Section 11 (`sections/12-order.tex:211–214`): for the
homogeneous part on the inner cubes, and for the solution itself across the
separating scales.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open AnomalousScaling AnomalousScaling.TwoLevel

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

private theorem one_mem_orth : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _

private theorem one_vec (y : Vec d) : matVecMul (1 : Mat d) y = y := Matrix.one_mulVec y

private theorem cube_preimage (x : Vec d) (l : ℤ) :
    cube (0 : Vec d) l = (fun q ↦ matVecMul (1 : Mat d) (q + x)) ⁻¹' cube x l := by
  simpa only [compare_rotCube_one] using cube_zero_eq_preimage_rotCube one_mem_orth x l

private theorem window_shift (x p : Vec d) :
    windowCoord (1 : Mat d) x p + x = p := by
  simpa only [one_vec] using motion_windowCoord one_mem_orth x p

private theorem memLp_shift {x : Vec d} {l : ℤ} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube x l))) :
    MemLp (fun q ↦ f (q + x)) 2 (volume.restrict (cube 0 l)) := by
  have h := hf.comp_measurePreserving (measurePreserving_cubeMotion one_mem_orth x (cube_preimage x l))
  refine h.ae_eq (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [Function.comp_apply, one_vec]

theorem cubeSlope_shift {x : Vec d} {l : ℤ} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (cube x l)))
    (hf' : MemLp (fun q ↦ f (q + x)) 2 (volume.restrict (cube 0 l))) :
    cubeSlope 0 l (fun q ↦ f (q + x)) = cubeSlope x l f := by
  have hmp := measurePreserving_windowCoord one_mem_orth (cube_preimage x l)
  have h := affineSlope_windowCoord one_mem_orth (cube_preimage x l) (cube_isDomain x l)
    (cube_isDomain 0 l) (hf.toLp f) (hf'.toLp _) 0 (by
      filter_upwards [hf.coeFn_toLp, hmp.quasiMeasurePreserving.ae hf'.coeFn_toLp] with p h₁ h₂
      rw [h₁, h₂, window_shift, add_zero])
  rw [cubeSlope_eq hf, cubeSlope_eq hf', h]
  exact (one_vec _).symm

theorem cubeExcess_shift (x : Vec d) (l : ℤ) (f : Vec d → ℝ) :
    cubeExcess 0 l (fun q ↦ f (q + x)) = cubeExcess x l f := by
  have hd (c : ℝ) (t : Vec d) : affineDistOn (cube x l) f c t =
      affineDistOn (cube 0 l) (fun q ↦ f (q + x)) (c + vecDot t x) t := by
    unfold affineDistOn normalizedL2On
    rw [← volumeAverage_windowCoord one_mem_orth (cube_preimage x l)]
    refine congrArg Real.sqrt (congrArg _ (funext fun p ↦ ?_))
    have hp : vecDot t p = vecDot t (windowCoord 1 x p) + vecDot t x := by
      rw [← vecDot_add_right, window_shift]
    simp only [window_shift, affineEval, hp]
    ring
  unfold cubeExcess affineExcessScaled affineExcessRaw
  refine congrArg _ (congrArg sInf (Set.ext fun z ↦ ⟨?_, ?_⟩))
  · rintro ⟨⟨c, t⟩, rfl⟩
    exact ⟨(c - vecDot t x, t), by simp only [hd, sub_add_cancel]⟩
  · rintro ⟨⟨c, t⟩, rfl⟩
    exact ⟨(c + vecDot t x, t), (hd c t).symm⟩

private theorem error_shift [NeZero d] (s : ℝ) (x : Vec d) (r : ℤ) (A : CoeffField d) (H : Mat d)
    (σ : ℝ) : homogErrorS s 1 0 r (fun y ↦ rigidPull 1 x A y - H) σ =
      homogErrorS s 1 x r (fun y ↦ A y - H) σ := by
  have hone (B : Mat d) : matTranspose (1 : Mat d) * B * 1 = B := by
    rw [Matrix.mul_one, show matTranspose (1 : Mat d) = 1 from Matrix.transpose_one, Matrix.one_mul]
  have h : rigidPull 1 0 (fun y ↦ rigidPull 1 x A y - H) = rigidPull 1 x (fun y ↦ A y - H) := by
    funext y
    simp only [rigidPull, hone, one_vec, add_zero]
  simp only [homogErrorS, homogError, h]

/-- Descent of the slope and the excess of a solution from `x + □_b` to `x + □_c`.
The error of the scale `r` is read with any constant skew shift and any positive
comparator. -/
theorem exists_centred_descent (d : ℕ) [NeZero d] :
    ∃ (k : ℕ) (ε C : ℝ), 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ C ∧
      ∀ (x : Vec d) (c b m : ℤ), c + k ≤ b → b ≤ m →
      ∀ A : CoeffField d, IsUniformlyElliptic (cube x m) A →
      ∀ σ : ℤ → ℝ, (∀ r ∈ Finset.Icc c b, 0 < σ r) →
      ∀ H : ℤ → Mat d, (∀ r ∈ Finset.Icc c b, matTranspose (H r) = -H r) →
      ∀ u : H1Function (cube x m), IsDivFormWeakSolutionOn A (cube x m) u 0 →
      let S := ∑ r ∈ Finset.Icc c b, homogErrorS (1 / 64) 1 x r (fun y ↦ A y - H r) (σ r)
      S ≤ ε → ∀ α : ℝ, cubeFit 1 x b u.toFun ≤ α →
      vecNorm (cubeSlope x c u.toFun - cubeSlope x b u.toFun) ≤
        C * (cubeExcess x b u.toFun + α * S) ∧
      cubeExcess x c u.toFun ≤
        C * ((3 : ℝ) ^ (-(((b : ℝ) - c) / 4)) * cubeExcess x b u.toFun + α * S) := by
  obtain ⟨k, ε, Cs, hk, hε, hCs, hdesc⟩ := Separation.qigrowB_descent d
  obtain ⟨C, hC, hdesc⟩ := hdesc 1 zero_le_one
  have hCs₀ : 0 < Cs := zero_lt_one.trans_le hCs
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  let D := ((3 : ℝ) ^ (d + 1)) ^ 2
  have hD : 1 ≤ D := one_le_pow₀ (one_le_pow₀ (by norm_num))
  refine ⟨k + 2, ε / Cs, 3 * D * C, div_pos hε.1 hCs₀, (div_le_self hε.1.le hCs).trans hε.2,
    one_le_mul_of_one_le_of_one_le (by linarith only [hD]) hC, ?_⟩
  intro x c b m hcb hbm A hA σ hσ H hH u hu S hS α hα
  push_cast at hcb
  -- transport to the origin
  have hsub : rotCube (1 : Mat d) x m ⊆ cube x m := (compare_rotCube_one x m).subset
  have hopen : IsOpen (rotCube (1 : Mat d) x m) := by
    rw [compare_rotCube_one]; exact (cube_isDomain x m).1
  let w := u.restrict hopen hsub
  have hw : IsDivFormWeakSolutionOn A (rotCube 1 x m) w 0 :=
    isDivFormWeakSolutionOn_restrict hopen hsub hu
  let v₀ := H1Function.rigidPull one_mem_orth x m w
  have hv₀ := isDivFormWeakSolutionOn_rigidPull one_mem_orth hw
  have hsub₀ : cube (0 : Vec d) m ⊆ openCubeSet (originCube d m) := (cube_zero_eq m).subset
  let v := v₀.restrict (cube_isDomain 0 m).1 hsub₀
  have hv : IsDivFormWeakSolutionOn (rigidPull 1 x A) (cube 0 m) v 0 := by
    have h := isDivFormWeakSolutionOn_restrict (cube_isDomain 0 m).1 hsub₀ hv₀
    have h0 : rigidPullVec (1 : Mat d) x 0 = 0 := by
      funext y
      simp [rigidPullVec, matVecMul_zero]
    rwa [h0] at h
  have hvf : v.toFun = fun q ↦ u.toFun (q + x) := by
    funext q
    change (H1Function.rigidPull one_mem_orth x m w).toFun q = _
    rw [H1Function.rigidPull_toFun, one_vec]
    rfl
  have hAell : IsUniformlyElliptic (cube 0 m) (rigidPull 1 x A) :=
    hA.rigidPull one_mem_orth (cube_preimage x m)
  have hmem {r : ℤ} (hr : r ≤ m) : MemLp u.toFun 2 (volume.restrict (cube x r)) :=
    memLp_child hr u.memL2
  have hvS {r : ℤ} (hr : r ≤ m) (h : MemLp v.toFun 2 (volume.restrict (cube 0 r))) :
      affineSlope (cube 0 r) (cube_isDomain 0 r) (h.toLp v.toFun) = cubeSlope x r u.toFun := by
    rw [← cubeSlope_eq h, hvf]
    exact cubeSlope_shift (hmem hr) (memLp_shift (hmem hr))
  have hvE (r : ℤ) : affineExcessScaled r (cube 0 r) v.toFun = cubeExcess x r u.toFun := by
    rw [hvf]
    exact cubeExcess_shift x r u.toFun
  let e (r : ℤ) := homogErrorS (1 / 64) 1 x r (fun y ↦ A y - H r) (σ r)
  have he (r : ℤ) : 0 ≤ e r := homogErrorS_nonneg (by norm_num) ..
  have hsubI : Finset.Icc (c + 2) b ⊆ Finset.Icc c b := Finset.Icc_subset_Icc_left (by omega)
  have hS₀ : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ he r
  have hSI : ∑ r ∈ Finset.Icc (c + 2) b, e r ≤ S :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubI fun r _ _ ↦ he r
  have hSε : S ≤ ε := hS.trans (div_le_self hε.1.le hCs)
  have hE₀ := cubeExcess_nonneg x b u.toFun
  have hα₀ : 0 ≤ α := (cubeFit_nonneg zero_le_one x b u.toFun).trans hα
  -- the descent at every level above `α`
  have key : ∀ δ : ℝ, 0 < δ →
      vecNorm (cubeSlope x c u.toFun - cubeSlope x b u.toFun) ≤
        C * (cubeExcess x b u.toFun + (α + δ) * S) ∧
      cubeExcess x (c + 2) u.toFun ≤ C * ((3 : ℝ) ^ (-(((b : ℝ) - ((c + 2 : ℤ) : ℝ)) / 4)) *
        cubeExcess x b u.toFun + (α + δ) * S) := by
    intro δ hδ
    have hαδ : 0 < α + δ := add_pos_of_nonneg_of_pos hα₀ hδ
    have h := hdesc (c + 2) b m (by omega) hbm (rigidPull 1 x A) hAell σ
      (fun r hr ↦ hσ r (hsubI hr)) H (fun r hr ↦ hH r (hsubI hr)) v hv (α + δ) hαδ
    simp only [error_shift] at h
    have h' := h (fun r hr ↦ (Finset.single_le_sum (fun r _ ↦ he r) (hsubI hr)).trans hSε)
      ((mul_le_mul_of_nonneg_left hSI hCs₀.le).trans
        ((mul_le_mul_of_nonneg_left hS hCs₀.le).trans
          ((mul_div_cancel₀ ε hCs₀.ne').le.trans hε.2))) hbm (by omega) (by omega)
    rw [hvS hbm, hvS (by omega : c + 2 - 2 ≤ m), hvE, hvE, show c + 2 - 2 = c by omega] at h'
    obtain ⟨h₁, h₂⟩ := h' (by
      unfold cubeFit at hα
      linarith only [hα, hδ])
    refine ⟨h₁.trans ?_, h₂.trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left hSI hαδ.le) _) hC₀
    · refine mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum fun r hr ↦ ?_) hSI) hαδ.le) _) hC₀
      refine mul_le_of_le_one_left (he r) (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_)
      have : ((c + 2 : ℤ) : ℝ) ≤ r := Int.cast_le.2 (Finset.mem_Icc.1 hr).1
      linarith only [this]
  have hlim {z X : ℝ} (h : ∀ δ : ℝ, 0 < δ → z ≤ C * (X + (α + δ) * S)) :
      z ≤ C * (X + α * S) := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hp : 0 < C * S + 1 := by positivity
    refine (h (η / (C * S + 1)) (div_pos hη hp)).trans ?_
    have h₁ : η / (C * S + 1) * (C * S) ≤ η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]
      nlinarith only [hη, mul_nonneg hC₀ hS₀]
    linarith only [h₁]
  have h₁ := hlim fun δ hδ ↦ (key δ hδ).1
  have h₂ := hlim fun δ hδ ↦ (key δ hδ).2
  have hDC : C ≤ 3 * D * C := le_mul_of_one_le_left hC₀ (by linarith only [hD])
  have hαS : 0 ≤ α * S := mul_nonneg hα₀ hS₀
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hDC (add_nonneg hE₀ hαS)), ?_⟩
  have h₃ := cubeExcess_child_le (v := c) (n := 2) rfl (hmem (by omega : c + 2 ≤ m))
  have hw : (3 : ℝ) ^ (-(((b : ℝ) - ((c + 2 : ℤ) : ℝ)) / 4)) ≤
      3 * (3 : ℝ) ^ (-(((b : ℝ) - c) / 4)) := by
    nth_rewrite 2 [← Real.rpow_one 3]
    rw [← Real.rpow_add three_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    linarith only
  have h₄ := mul_le_mul_of_nonneg_right hw hE₀
  refine h₃.trans ((mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hD)).trans ?_)
  have h₅ : C * ((3 : ℝ) ^ (-(((b : ℝ) - ((c + 2 : ℤ) : ℝ)) / 4)) * cubeExcess x b u.toFun + α * S) ≤
      3 * C * ((3 : ℝ) ^ (-(((b : ℝ) - c) / 4)) * cubeExcess x b u.toFun + α * S) := by
    rw [mul_comm 3 C, mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC₀
    linarith only [h₄, hαS]
  exact (mul_le_mul_of_nonneg_left h₅ (zero_le_one.trans hD)).trans_eq (by ring)

end QuenchedIntermittency.OrderBlock
